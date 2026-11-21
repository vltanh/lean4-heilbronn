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

/-! The scalar contradiction of the CR/SH route Rppmmmppmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpmpm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (6,2,5) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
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

def seeds : List Endpoint := [⟨149, false, (230793/500000)⟩, ⟨378, false, (532066839841/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨349, false, (102431257627/125000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨258, false, (819439720959/1000000000000)⟩, ⟨125, false, (825487579281/1000000000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨239, false, (373257/500000)⟩, ⟨89, false, (172238262971/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨45, false, (6371502351/10000000000)⟩, ⟨39, false, (25892343163/31250000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (174863668253/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (357794399311/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (33646507457/62500000000)⟩, ⟨34, true, (7256363917/20000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (230793/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((230793/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (532066839841/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((532066839841/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,9) true (102431257627/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((102431257627/125000000000))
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
    cap_seed hs (3,4,5) true (230812155819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((230812155819/500000000000))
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
    cap_seed hs (2,5,1) true (825487579281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((825487579281/1000000000000))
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
    cap_seed hs (0,8,9) true (172238262971/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((172238262971/200000000000))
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
    cap_seed hs (0,3,9) true (25892343163/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((25892343163/31250000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (269187844181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-269187844181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (174863668253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-174863668253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (269207/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-269207/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (357794399311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-357794399311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (33646507457/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-33646507457/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7256363917/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7256363917/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (1,[456, 38]), (-1,[356, 48]), (-1,[346, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 2 5 8 9
def clause : Clause := [[(1,[258, 349]), (-1,[589, 234]), (-1,[289, 345]), (-1,[259, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [[(1,[26, 358]), (-1,[268, 35]), (-1,[68, 235]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(1,[46, 358]), (-1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(1,[267, 358]), (-1,[678, 235]), (-1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 6 8
def clause : Clause := [[(-1,[36, 478]), (-1,[368, 47]), (-1,[68, 347]), (1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 7 3 4 5 6
def clause : Clause := [[(-1,[345, 167]), (1,[456, 137]), (-1,[356, 147]), (-1,[346, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 2 4 5 7
def clause : Clause := [[(-1,[245, 678]), (-1,[457, 268]), (-1,[257, 468]), (1,[247, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(-1,[12, 146]), (-1,[14, 126]), (1,[16, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 8 3 5 7 9
def clause : Clause := [[(1,[357, 289]), (-1,[579, 238]), (-1,[379, 258]), (-1,[359, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (-1,[167, 345]), (1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (-1,[178, 345]), (1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (1,[157, 39]), (-1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 6 0 3 5 7
def clause : Clause := [[(-1,[35, 167]), (-1,[357, 16]), (-1,[57, 136]), (1,[37, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 6 0 5 7 9
def clause : Clause := [[(-1,[57, 169]), (-1,[579, 16]), (1,[79, 156]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 6 2 4 5 7
def clause : Clause := [[(-1,[245, 167]), (-1,[457, 126]), (-1,[257, 146]), (1,[247, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 3 4 5 9
def clause : Clause := [[(-1,[345, 179]), (-1,[459, 137]), (-1,[359, 147]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(1,[56]), (-1,[68]), (-1,[58]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (4,5,9,7,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,3) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 68, 57], ⟨26, false, (191949/500000)⟩⟩, ⟨.polynomial 1, [8, 52, 48], ⟨456, false, (441/1600)⟩⟩, ⟨.polynomial 2, [5, 49, 47], ⟨568, false, (275659/1000000)⟩⟩, ⟨.polynomial 3, [84, 67, 82, 69, 27], ⟨123, true, (110173/1000000)⟩⟩, ⟨.polynomial 4, [83, 66, 82, 68, 13], ⟨24, true, (211713/1000000)⟩⟩, ⟨.polynomial 5, [84, 59, 83, 63, 14], ⟨29, true, (108749/1000000)⟩⟩, ⟨.polynomial 6, [87, 59, 82, 72, 27], ⟨235, true, (26271/125000)⟩⟩, ⟨.polynomial 7, [84, 54, 83, 58, 14], ⟨36, true, (3631/20000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (3631/20000)⟩, ⟨235, true, (26271/125000)⟩, ⟨29, true, (108749/1000000)⟩, ⟨24, true, (211713/1000000)⟩, ⟨123, true, (110173/1000000)⟩, ⟨568, false, (275659/1000000)⟩, ⟨456, false, (441/1600)⟩, ⟨26, false, (191949/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 55, 1, 59, 15], ⟨236, true, (98549/1000000)⟩⟩, ⟨.polynomial 9, [61, 56, 60, 57, 16], ⟨136, true, (248277/1000000)⟩⟩, ⟨.polynomial 10, [5, 46, 84, 72, 23], ⟨48, true, (19549/125000)⟩⟩, ⟨.polynomial 11, [77, 52, 75, 64, 17], ⟨245, true, (105649/500000)⟩⟩, ⟨.polynomial 12, [88, 72, 84, 5, 35], ⟨357, true, (50443/500000)⟩⟩, ⟨.polynomial 13, [92, 65, 87, 9, 26], ⟨13, true, (108839/1000000)⟩⟩, ⟨.polynomial 14, [76, 44, 68, 53, 24], ⟨489, true, (110427/1000000)⟩⟩, ⟨.polynomial 15, [70, 57, 69, 58, 29], ⟨789, true, (24243/200000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (24243/200000)⟩, ⟨489, true, (110427/1000000)⟩, ⟨13, true, (108839/1000000)⟩, ⟨357, true, (50443/500000)⟩, ⟨245, true, (105649/500000)⟩, ⟨48, true, (19549/125000)⟩, ⟨136, true, (248277/1000000)⟩, ⟨236, true, (98549/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 1, 70, 54, 28], ⟨589, true, (109553/1000000)⟩⟩, ⟨.polynomial 17, [70, 85, 64, 6, 68, 88, 36], ⟨456, true, (4143/31250)⟩⟩, ⟨.polynomial 18, [1, 84, 72, 71, 77, 67, 28], ⟨349, true, (61051/200000)⟩⟩, ⟨.polynomial 19, [76, 95, 87, 12, 97, 66, 22], ⟨26, true, (206989/1000000)⟩⟩, ⟨.polynomial 19, [19, 23, 88, 13, 98, 67, 96], ⟨268, false, (244709/1000000)⟩⟩, ⟨.polynomial 20, [56, 97, 89, 74, 10, 68, 24], ⟨46, true, (49039/250000)⟩⟩, ⟨.polynomial 21, [48, 15, 78, 69, 79, 9, 25], ⟨267, true, (7429/62500)⟩⟩, ⟨.polynomial 22, [60, 65, 51, 4, 59, 66, 25], ⟨478, true, (116351/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (116351/1000000)⟩, ⟨267, true, (7429/62500)⟩, ⟨46, true, (49039/250000)⟩, ⟨268, false, (244709/1000000)⟩, ⟨26, true, (206989/1000000)⟩, ⟨349, true, (61051/200000)⟩, ⟨456, true, (4143/31250)⟩, ⟨589, true, (109553/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [16, 0, 69, 97, 92, 74, 43], ⟨467, true, (100141/1000000)⟩⟩, ⟨.polynomial 24, [87, 56, 10, 85, 79, 65, 37], ⟨578, true, (57883/500000)⟩⟩, ⟨.polynomial 25, [104, 53, 80, 96, 20, 54, 41], ⟨127, true, (58409/500000)⟩⟩, ⟨.polynomial 26, [80, 56, 74, 64, 78, 60, 25], ⟨137, true, (156897/1000000)⟩⟩, ⟨.polynomial 27, [92, 96, 102, 85, 107, 63, 52], ⟨168, true, (122707/1000000)⟩⟩, ⟨.polynomial 28, [82, 97, 104, 74, 105, 64, 26], ⟨34, true, (369877/1000000)⟩⟩, ⟨.polynomial 28, [83, 98, 105, 75, 106, 65, 51], ⟨568, true, (60827/500000)⟩⟩, ⟨.polynomial 29, [19, 57, 71, 88, 91, 66, 28], ⟨247, true, (134037/1000000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (134037/1000000)⟩, ⟨568, true, (60827/500000)⟩, ⟨34, true, (369877/1000000)⟩, ⟨168, true, (122707/1000000)⟩, ⟨137, true, (156897/1000000)⟩, ⟨127, true, (58409/500000)⟩, ⟨578, true, (57883/500000)⟩, ⟨467, true, (100141/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [2, 60, 106, 76, 18, 8, 38], ⟨78, true, (142677/1000000)⟩⟩, ⟨.polynomial 31, [86, 60, 74, 76, 85, 64, 37], ⟨479, true, (116503/1000000)⟩⟩, ⟨.polynomial 32, [14, 102, 91], ⟨28, true, (392989/1000000)⟩⟩, ⟨.polynomial 33, [27, 13, 86], ⟨34, true, (235353/500000)⟩⟩, ⟨.polynomial 34, [28, 104, 81], ⟨38, true, (7351/20000)⟩⟩, ⟨.polynomial 35, [4, 104, 21], ⟨89, true, (89223/250000)⟩⟩, ⟨.polynomial 36, [29, 101, 89], ⟨234, true, (284549/1000000)⟩⟩, ⟨.polynomial 37, [16, 94, 64], ⟨269, true, (9527/31250)⟩⟩]
def state4 : List Endpoint := [⟨269, true, (9527/31250)⟩, ⟨234, true, (284549/1000000)⟩, ⟨89, true, (89223/250000)⟩, ⟨38, true, (7351/20000)⟩, ⟨34, true, (235353/500000)⟩, ⟨28, true, (392989/1000000)⟩, ⟨479, true, (116503/1000000)⟩, ⟨78, true, (142677/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨269, true, (9527/31250)⟩, ⟨234, true, (284549/1000000)⟩, ⟨89, true, (89223/250000)⟩, ⟨38, true, (7351/20000)⟩, ⟨34, true, (235353/500000)⟩, ⟨28, true, (392989/1000000)⟩, ⟨479, true, (116503/1000000)⟩, ⟨78, true, (142677/1000000)⟩, ⟨247, true, (134037/1000000)⟩, ⟨568, true, (60827/500000)⟩, ⟨168, true, (122707/1000000)⟩, ⟨137, true, (156897/1000000)⟩, ⟨127, true, (58409/500000)⟩, ⟨578, true, (57883/500000)⟩, ⟨467, true, (100141/1000000)⟩, ⟨478, true, (116351/1000000)⟩, ⟨46, true, (49039/250000)⟩, ⟨268, false, (244709/1000000)⟩, ⟨26, true, (206989/1000000)⟩, ⟨456, true, (4143/31250)⟩, ⟨589, true, (109553/1000000)⟩, ⟨789, true, (24243/200000)⟩, ⟨48, true, (19549/125000)⟩, ⟨136, true, (248277/1000000)⟩, ⟨236, true, (98549/1000000)⟩, ⟨36, true, (3631/20000)⟩, ⟨29, true, (108749/1000000)⟩, ⟨456, false, (441/1600)⟩, ⟨149, false, (230793/500000)⟩, ⟨378, false, (532066839841/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨349, false, (102431257627/125000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨125, false, (825487579281/1000000000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨45, false, (6371502351/10000000000)⟩, ⟨39, false, (25892343163/31250000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (174863668253/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (33646507457/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 29, 30, 31, 32, 34, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 72, 73, 74, 75, 77, 78, 79, 81, 83, 85, 86, 87, 88, 91, 92, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [67, 35, 21], ⟨278, false, (13123/20000)⟩⟩, ⟨.polynomial 39, [65, 63, 20], ⟨345, true, (19911/62500)⟩⟩, ⟨.polynomial 40, [66, 63, 16], ⟨347, true, (286141/1000000)⟩⟩, ⟨.polynomial 41, [65, 63, 12], ⟨358, true, (153827/500000)⟩⟩, ⟨.polynomial 42, [27, 64, 14], ⟨138, true, (28999/62500)⟩⟩, ⟨.polynomial 43, [16, 64, 54], ⟨139, true, (342897/1000000)⟩⟩, ⟨.polynomial 44, [61, 21, 56], ⟨148, true, (302351/1000000)⟩⟩, ⟨.polynomial 45, [59, 20, 57], ⟨158, true, (150883/500000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (150883/500000)⟩, ⟨148, true, (302351/1000000)⟩, ⟨139, true, (342897/1000000)⟩, ⟨138, true, (28999/62500)⟩, ⟨358, true, (153827/500000)⟩, ⟨347, true, (286141/1000000)⟩, ⟨345, true, (19911/62500)⟩, ⟨278, false, (13123/20000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [13, 7], ⟨27, true, (70463/500000)⟩⟩, ⟨.polynomial 47, [12, 38], ⟨37, true, (35277/200000)⟩⟩, ⟨.polynomial 48, [92, 51], ⟨15, true, (105231/1000000)⟩⟩, ⟨.polynomial 49, [8, 45], ⟨357, true, (157021/1000000)⟩⟩, ⟨.polynomial 50, [13], ⟨123, true, (284549/1000000)⟩⟩, ⟨.polynomial 51, [78], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 52, [12], ⟨135, false, (42589/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [62, 85, 95, 6, 19, 16, 13], ⟨347, true, (316589/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (316589/1000000)⟩, ⟨135, false, (42589/62500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (284549/1000000)⟩, ⟨357, true, (157021/1000000)⟩, ⟨15, true, (105231/1000000)⟩, ⟨37, true, (35277/200000)⟩, ⟨27, true, (70463/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 86, 96, 7, 38, 88, 73], ⟨478, true, (126613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [63, 85, 94, 35, 104, 60], ⟨36, false, (359633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [64, 86, 95, 36, 44, 53], ⟨269, false, (284277/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [65, 87, 96, 37, 21, 85], ⟨689, true, (42873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 8, 100, 10, 98, 14, 71], ⟨179, true, (4781/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [64, 81, 98, 46, 104, 19, 78], ⟨456, true, (2528/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 82, 99, 47, 104, 87, 15], ⟨146, true, (22249/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 83, 100, 48, 104, 7, 6], ⟨467, true, (141339/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (141339/1000000)⟩, ⟨146, true, (22249/62500)⟩, ⟨456, true, (2528/15625)⟩, ⟨179, true, (4781/40000)⟩, ⟨689, true, (42873/250000)⟩, ⟨269, false, (284277/500000)⟩, ⟨36, false, (359633/1000000)⟩, ⟨478, true, (126613/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 84, 101, 49, 103, 35, 74], ⟨167, true, (324/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [67, 84, 101, 15, 108, 23, 81], ⟨457, true, (34799/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [66, 32, 102, 107, 44, 99, 26], ⟨267, true, (33653/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [67, 33, 103, 108, 32, 99, 93], ⟨278, true, (172223/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [68, 34, 104, 109, 105, 82, 8], ⟨678, true, (102209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 84, 41, 37, 98, 85, 80], ⟨579, true, (112759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [68, 36, 97, 38, 115, 112, 108], ⟨17, true, (56437/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 83, 43, 101, 32, 29, 96], ⟨347, true, (335493/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (335493/1000000)⟩, ⟨17, true, (56437/500000)⟩, ⟨579, true, (112759/1000000)⟩, ⟨678, true, (102209/1000000)⟩, ⟨278, true, (172223/500000)⟩, ⟨267, true, (33653/250000)⟩, ⟨457, true, (34799/250000)⟩, ⟨167, true, (324/3125)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [69, 84, 44, 102, 56, 94, 55], ⟨367, true, (55559/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 81, 100, 6, 50, 68], ⟨278, false, (625657/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 82, 101, 7, 100, 14], ⟨789, true, (14157/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,9, false⟩, [1, 6, 103, 8, 104, 5, 55], ⟨569, true, (13771/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [70, 14, 98, 100, 40, 120], ⟨36, true, (40657/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, false⟩, [71, 15, 99, 101, 81, 78], ⟨56, false, (651489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [72, 16, 100, 102, 25, 112, 109], ⟨126, true, (43603/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [73, 17, 101, 103, 72, 97], ⟨146, false, (248797/500000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (248797/500000)⟩, ⟨126, true, (43603/125000)⟩, ⟨56, false, (651489/1000000)⟩, ⟨36, true, (40657/200000)⟩, ⟨569, true, (13771/100000)⟩, ⟨789, true, (14157/100000)⟩, ⟨278, false, (625657/1000000)⟩, ⟨367, true, (55559/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, false, (248797/500000)⟩, ⟨126, true, (43603/125000)⟩, ⟨56, false, (651489/1000000)⟩, ⟨36, true, (40657/200000)⟩, ⟨569, true, (13771/100000)⟩, ⟨789, true, (14157/100000)⟩, ⟨367, true, (55559/500000)⟩, ⟨347, true, (335493/1000000)⟩, ⟨17, true, (56437/500000)⟩, ⟨579, true, (112759/1000000)⟩, ⟨678, true, (102209/1000000)⟩, ⟨278, true, (172223/500000)⟩, ⟨457, true, (34799/250000)⟩, ⟨167, true, (324/3125)⟩, ⟨467, true, (141339/1000000)⟩, ⟨146, true, (22249/62500)⟩, ⟨456, true, (2528/15625)⟩, ⟨179, true, (4781/40000)⟩, ⟨36, false, (359633/1000000)⟩, ⟨135, false, (42589/62500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (284549/1000000)⟩, ⟨15, true, (105231/1000000)⟩, ⟨158, true, (150883/500000)⟩, ⟨148, true, (302351/1000000)⟩, ⟨138, true, (28999/62500)⟩, ⟨358, true, (153827/500000)⟩, ⟨345, true, (19911/62500)⟩, ⟨234, true, (284549/1000000)⟩, ⟨28, true, (392989/1000000)⟩, ⟨78, true, (142677/1000000)⟩, ⟨568, true, (60827/500000)⟩, ⟨168, true, (122707/1000000)⟩, ⟨137, true, (156897/1000000)⟩, ⟨46, true, (49039/250000)⟩, ⟨26, true, (206989/1000000)⟩, ⟨589, true, (109553/1000000)⟩, ⟨136, true, (248277/1000000)⟩, ⟨456, false, (441/1600)⟩, ⟨149, false, (230793/500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨349, false, (102431257627/125000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨39, false, (25892343163/31250000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (33646507457/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 25, 26, 27, 29, 32, 33, 35, 36, 38, 41, 45, 47, 49, 50, 51, 56, 58, 60, 63, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 85, 86, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 107, 108, 110, 112, 113, 114, 115, 117, 118, 120, 121, 124, 125, 126] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 4,9, true⟩, [44, 16, 63, 65, 42, 59], ⟨469, false, (235269/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [45, 17, 64, 66, 20, 21], ⟨156, false, (468509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [46, 18, 65, 67, 43, 62], ⟨568, false, (256909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [46, 18, 40, 68, 31, 24], ⟨236, true, (110929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [47, 62, 37, 11, 32, 25], ⟨237, true, (160047/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [46, 36, 67, 68, 0, 74, 16], ⟨267, true, (161321/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 7,9, true⟩, [47, 37, 68, 69, 67, 15, 11], ⟨679, true, (26691/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [47, 24, 68, 40, 70, 63, 11], ⟨567, true, (32059/250000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (32059/250000)⟩, ⟨679, true, (26691/250000)⟩, ⟨267, true, (161321/1000000)⟩, ⟨237, true, (160047/1000000)⟩, ⟨236, true, (110929/1000000)⟩, ⟨568, false, (256909/1000000)⟩, ⟨156, false, (468509/1000000)⟩, ⟨469, false, (235269/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [48, 25, 69, 41, 34, 31, 44], ⟨578, true, (6791/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [9, 22, 23, 67, 37, 30, 5], ⟨237, true, (9821/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [10, 23, 24, 68, 82, 11], ⟨127, true, (8869/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [11, 24, 25, 69, 38, 30, 74], ⟨357, false, (328323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 25, 26, 70, 78, 49], ⟨137, true, (95503/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [11, 26, 5, 68, 93, 92, 48], ⟨27, true, (39197/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [12, 27, 6, 69, 74, 38, 71], ⟨478, true, (150301/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,9, true⟩, [13, 28, 7, 70, 74, 54, 14], ⟨479, false, (343379/1000000)⟩⟩]
def state11 : List Endpoint := [⟨479, false, (343379/1000000)⟩, ⟨478, true, (150301/1000000)⟩, ⟨27, true, (39197/250000)⟩, ⟨137, true, (95503/500000)⟩, ⟨357, false, (328323/1000000)⟩, ⟨127, true, (8869/50000)⟩, ⟨237, true, (9821/50000)⟩, ⟨578, true, (6791/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 53, [2, 92, 85], ⟨25, true, (85697/250000)⟩⟩, ⟨.polynomial 54, [20, 51, 82], ⟨34, true, (492441/1000000)⟩⟩, ⟨.polynomial 55, [95, 94, 30], ⟨45, true, (81299/250000)⟩⟩, ⟨.polynomial 56, [96, 27, 77], ⟨14, true, (149437/500000)⟩⟩, ⟨.polynomial 57, [96, 50, 11], ⟨58, true, (101363/250000)⟩⟩, ⟨.polynomial 58, [17, 92, 86], ⟨234, true, (296929/1000000)⟩⟩, ⟨.polynomial 59, [91, 89, 31], ⟨259, true, (298759/1000000)⟩⟩, ⟨.polynomial 60, [24, 91, 55], ⟨128, true, (564531/1000000)⟩⟩]
def state12 : List Endpoint := [⟨128, true, (564531/1000000)⟩, ⟨259, true, (298759/1000000)⟩, ⟨234, true, (296929/1000000)⟩, ⟨58, true, (101363/250000)⟩, ⟨14, true, (149437/500000)⟩, ⟨45, true, (81299/250000)⟩, ⟨34, true, (492441/1000000)⟩, ⟨25, true, (85697/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [18, 92, 34], ⟨278, true, (35653/100000)⟩⟩, ⟨.polynomial 1, [90, 88, 41], ⟨345, true, (21737/62500)⟩⟩, ⟨.polynomial 62, [91, 63, 41], ⟨134, true, (697261/1000000)⟩⟩, ⟨.polynomial 63, [14, 88, 44], ⟨139, true, (403531/1000000)⟩⟩, ⟨.polynomial 64, [34, 90, 38], ⟨378, true, (306327/1000000)⟩⟩, ⟨.polynomial 65, [87, 14, 82], ⟨148, true, (336301/1000000)⟩⟩, ⟨.polynomial 66, [85, 22, 43], ⟨156, true, (81229/250000)⟩⟩, ⟨.polynomial 67, [86, 22, 84], ⟨158, true, (14231/40000)⟩⟩]
def state13 : List Endpoint := [⟨158, true, (14231/40000)⟩, ⟨156, true, (81229/250000)⟩, ⟨148, true, (336301/1000000)⟩, ⟨378, true, (306327/1000000)⟩, ⟨139, true, (403531/1000000)⟩, ⟨134, true, (697261/1000000)⟩, ⟨345, true, (21737/62500)⟩, ⟨278, true, (35653/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨158, true, (14231/40000)⟩, ⟨156, true, (81229/250000)⟩, ⟨148, true, (336301/1000000)⟩, ⟨378, true, (306327/1000000)⟩, ⟨139, true, (403531/1000000)⟩, ⟨134, true, (697261/1000000)⟩, ⟨345, true, (21737/62500)⟩, ⟨278, true, (35653/100000)⟩, ⟨128, true, (564531/1000000)⟩, ⟨259, true, (298759/1000000)⟩, ⟨234, true, (296929/1000000)⟩, ⟨58, true, (101363/250000)⟩, ⟨14, true, (149437/500000)⟩, ⟨45, true, (81299/250000)⟩, ⟨34, true, (492441/1000000)⟩, ⟨25, true, (85697/250000)⟩, ⟨479, false, (343379/1000000)⟩, ⟨357, false, (328323/1000000)⟩, ⟨127, true, (8869/50000)⟩, ⟨237, true, (9821/50000)⟩, ⟨578, true, (6791/40000)⟩, ⟨567, true, (32059/250000)⟩, ⟨679, true, (26691/250000)⟩, ⟨568, false, (256909/1000000)⟩, ⟨156, false, (468509/1000000)⟩, ⟨126, true, (43603/125000)⟩, ⟨56, false, (651489/1000000)⟩, ⟨367, true, (55559/500000)⟩, ⟨17, true, (56437/500000)⟩, ⟨579, true, (112759/1000000)⟩, ⟨457, true, (34799/250000)⟩, ⟨167, true, (324/3125)⟩, ⟨146, true, (22249/62500)⟩, ⟨179, true, (4781/40000)⟩, ⟨36, false, (359633/1000000)⟩, ⟨135, false, (42589/62500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (284549/1000000)⟩, ⟨15, true, (105231/1000000)⟩, ⟨138, true, (28999/62500)⟩, ⟨358, true, (153827/500000)⟩, ⟨28, true, (392989/1000000)⟩, ⟨456, false, (441/1600)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨349, false, (102431257627/125000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨39, false, (25892343163/31250000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (33646507457/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 29, 30, 33, 34, 38, 40, 41, 44, 45, 47, 49, 50, 51, 52, 53, 54, 57, 58, 61, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [31, 33, 22], ⟨169, true, (329969/1000000)⟩⟩, ⟨.polynomial 4, [80, 71, 42, 73, 50], ⟨24, true, (285471/1000000)⟩⟩, ⟨.polynomial 7, [16, 66, 80, 68, 49], ⟨36, true, (12979/62500)⟩⟩, ⟨.polynomial 69, [13, 68, 40, 9, 49], ⟨235, true, (59131/200000)⟩⟩, ⟨.polynomial 8, [14, 68, 0, 70, 51], ⟨236, true, (119383/1000000)⟩⟩, ⟨.polynomial 9, [10, 69, 71, 70, 52], ⟨136, true, (124467/500000)⟩⟩, ⟨.polynomial 70, [51, 41, 12, 10, 11], ⟨359, false, (299779/500000)⟩⟩, ⟨.polynomial 71, [20, 64, 45, 67, 43], ⟨59, true, (2044/15625)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (2044/15625)⟩, ⟨359, false, (299779/500000)⟩, ⟨136, true, (124467/500000)⟩, ⟨236, true, (119383/1000000)⟩, ⟨235, true, (59131/200000)⟩, ⟨36, true, (12979/62500)⟩, ⟨24, true, (285471/1000000)⟩, ⟨169, true, (329969/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [14, 65, 73, 68, 44], ⟨359, true, (10773/40000)⟩⟩, ⟨.polynomial 72, [15, 66, 74, 69, 2], ⟨145, true, (137457/1000000)⟩⟩, ⟨.polynomial 73, [71, 67, 70, 10, 46], ⟨589, true, (17049/125000)⟩⟩, ⟨.polynomial 13, [90, 16, 23, 48, 62], ⟨13, true, (171219/1000000)⟩⟩, ⟨.polynomial 74, [91, 44, 24, 37, 63], ⟨16, true, (39227/250000)⟩⟩, ⟨.polynomial 75, [92, 15, 25, 21, 64], ⟨18, true, (228461/1000000)⟩⟩, ⟨.polynomial 76, [55, 16, 0, 84, 63], ⟨48, true, (47087/200000)⟩⟩, ⟨.polynomial 17, [21, 89, 79, 0, 81, 26, 68], ⟨456, true, (41313/250000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (41313/250000)⟩, ⟨48, true, (47087/200000)⟩, ⟨18, true, (228461/1000000)⟩, ⟨16, true, (39227/250000)⟩, ⟨13, true, (171219/1000000)⟩, ⟨589, true, (17049/125000)⟩, ⟨145, true, (137457/1000000)⟩, ⟨359, true, (10773/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 77, [22, 24, 6, 89, 81, 86, 62], ⟨258, true, (82093/200000)⟩⟩, ⟨.polynomial 78, [46, 90, 79, 0, 8, 24, 65], ⟨357, true, (166231/1000000)⟩⟩, ⟨.polynomial 19, [86, 96, 92, 14, 59, 82, 62], ⟨26, true, (247173/1000000)⟩⟩, ⟨.polynomial 20, [77, 97, 93, 25, 4, 83, 63], ⟨46, true, (225937/1000000)⟩⟩, ⟨.polynomial 79, [52, 2, 51, 26, 79, 84, 55], ⟨467, true, (3049/20000)⟩⟩, ⟨.polynomial 80, [80, 61, 77, 27, 23, 3, 56], ⟨478, true, (85747/500000)⟩⟩, ⟨.polynomial 81, [20, 86, 35, 17, 37, 88, 56], ⟨245, true, (270417/1000000)⟩⟩, ⟨.polynomial 82, [6, 85, 12, 42, 32, 26, 71], ⟨357, true, (44947/250000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (44947/250000)⟩, ⟨245, true, (270417/1000000)⟩, ⟨478, true, (85747/500000)⟩, ⟨467, true, (3049/20000)⟩, ⟨46, true, (225937/1000000)⟩, ⟨26, true, (247173/1000000)⟩, ⟨357, true, (166231/1000000)⟩, ⟨258, true, (82093/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [62, 86, 52, 15, 100, 28, 76], ⟨157, true, (18759/200000)⟩⟩, ⟨.polynomial 84, [35, 26, 97, 89, 62, 9, 71], ⟨256, true, (110559/500000)⟩⟩, ⟨.polynomial 85, [104, 57, 2, 13, 102, 20, 50], ⟨37, true, (5719/25000)⟩⟩, ⟨.polynomial 86, [103, 26, 56, 14, 19, 58, 51], ⟨79, true, (33053/250000)⟩⟩, ⟨.polynomial 87, [5, 59, 58, 53, 97, 60, 52], ⟨247, true, (234143/1000000)⟩⟩, ⟨.polynomial 26, [35, 60, 93, 88, 95, 4, 71], ⟨137, true, (96927/500000)⟩⟩, ⟨.polynomial 88, [36, 63, 90, 0, 21, 89, 75], ⟨157, true, (20659/200000)⟩⟩, ⟨.polynomial 28, [37, 105, 44, 94, 109, 89, 85], ⟨568, true, (134413/1000000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (134413/1000000)⟩, ⟨157, true, (20659/200000)⟩, ⟨137, true, (96927/500000)⟩, ⟨247, true, (234143/1000000)⟩, ⟨79, true, (33053/250000)⟩, ⟨37, true, (5719/25000)⟩, ⟨256, true, (110559/500000)⟩, ⟨157, true, (18759/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨568, true, (134413/1000000)⟩, ⟨157, true, (20659/200000)⟩, ⟨137, true, (96927/500000)⟩, ⟨247, true, (234143/1000000)⟩, ⟨79, true, (33053/250000)⟩, ⟨37, true, (5719/25000)⟩, ⟨256, true, (110559/500000)⟩, ⟨478, true, (85747/500000)⟩, ⟨467, true, (3049/20000)⟩, ⟨46, true, (225937/1000000)⟩, ⟨26, true, (247173/1000000)⟩, ⟨456, true, (41313/250000)⟩, ⟨18, true, (228461/1000000)⟩, ⟨13, true, (171219/1000000)⟩, ⟨589, true, (17049/125000)⟩, ⟨145, true, (137457/1000000)⟩, ⟨359, true, (10773/40000)⟩, ⟨136, true, (124467/500000)⟩, ⟨236, true, (119383/1000000)⟩, ⟨36, true, (12979/62500)⟩, ⟨158, true, (14231/40000)⟩, ⟨378, true, (306327/1000000)⟩, ⟨134, true, (697261/1000000)⟩, ⟨345, true, (21737/62500)⟩, ⟨14, true, (149437/500000)⟩, ⟨45, true, (81299/250000)⟩, ⟨34, true, (492441/1000000)⟩, ⟨479, false, (343379/1000000)⟩, ⟨357, false, (328323/1000000)⟩, ⟨127, true, (8869/50000)⟩, ⟨578, true, (6791/40000)⟩, ⟨567, true, (32059/250000)⟩, ⟨568, false, (256909/1000000)⟩, ⟨126, true, (43603/125000)⟩, ⟨56, false, (651489/1000000)⟩, ⟨367, true, (55559/500000)⟩, ⟨17, true, (56437/500000)⟩, ⟨579, true, (112759/1000000)⟩, ⟨167, true, (324/3125)⟩, ⟨146, true, (22249/62500)⟩, ⟨179, true, (4781/40000)⟩, ⟨135, false, (42589/62500)⟩, ⟨138, true, (28999/62500)⟩, ⟨358, true, (153827/500000)⟩, ⟨456, false, (441/1600)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨39, false, (25892343163/31250000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (33646507457/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 16, 18, 20, 21, 22, 23, 26, 27, 29, 32, 35, 37, 38, 44, 45, 46, 48, 49, 50, 52, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 67, 71, 72, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [22, 72, 24, 63, 13, 58, 54], ⟨168, true, (129533/1000000)⟩⟩, ⟨.polynomial 30, [27, 57, 25, 22, 14, 8, 48], ⟨78, true, (190437/1000000)⟩⟩, ⟨.polynomial 31, [25, 42, 17, 64, 24, 39, 43], ⟨479, true, (195143/1000000)⟩⟩, ⟨.polynomial 31, [44, 30, 26, 43, 18, 65, 25], ⟨579, false, (64407/250000)⟩⟩, ⟨.polynomial 90, [24, 66, 46, 41, 47, 44, 45], ⟨789, true, (179297/1000000)⟩⟩, ⟨.polynomial 32, [15, 77, 73], ⟨28, true, (433173/1000000)⟩⟩, ⟨.polynomial 33, [25, 15, 72], ⟨34, true, (526601/1000000)⟩⟩, ⟨.polynomial 91, [41, 79, 39], ⟨58, false, (407699/500000)⟩⟩]
def state18 : List Endpoint := [⟨58, false, (407699/500000)⟩, ⟨34, true, (526601/1000000)⟩, ⟨28, true, (433173/1000000)⟩, ⟨789, true, (179297/1000000)⟩, ⟨579, false, (64407/250000)⟩, ⟨479, true, (195143/1000000)⟩, ⟨78, true, (190437/1000000)⟩, ⟨168, true, (129533/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 92, [82, 6, 38], ⟨58, true, (113303/250000)⟩⟩, ⟨.polynomial 36, [27, 80, 75], ⟨234, true, (305383/1000000)⟩⟩, ⟨.polynomial 93, [79, 39, 11], ⟨125, true, (14947/40000)⟩⟩, ⟨.polynomial 94, [17, 79, 11], ⟨258, true, (448531/1000000)⟩⟩, ⟨.polynomial 95, [45, 80, 11], ⟨128, true, (571357/1000000)⟩⟩, ⟨.polynomial 39, [79, 77, 24], ⟨345, true, (87813/250000)⟩⟩, ⟨.polynomial 96, [80, 31, 53], ⟨134, true, (348959/500000)⟩⟩, ⟨.polynomial 40, [81, 50, 23], ⟨347, true, (44571/125000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (44571/125000)⟩, ⟨134, true, (348959/500000)⟩, ⟨345, true, (87813/250000)⟩, ⟨128, true, (571357/1000000)⟩, ⟨258, true, (448531/1000000)⟩, ⟨125, true, (14947/40000)⟩, ⟨234, true, (305383/1000000)⟩, ⟨58, true, (113303/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 41, [80, 79, 16], ⟨358, true, (320413/1000000)⟩⟩, ⟨.polynomial 97, [45, 79, 13], ⟨359, false, (492951/1000000)⟩⟩, ⟨.polynomial 44, [77, 25, 74], ⟨148, true, (178747/500000)⟩⟩, ⟨.polynomial 98, [20, 50, 57], ⟨156, true, (335211/1000000)⟩⟩, ⟨.polynomial 99, [76, 60, 15], ⟨189, true, (195911/500000)⟩⟩, ⟨.polynomial 49, [5, 69], ⟨357, true, (48917/250000)⟩⟩, ⟨.polynomial 50, [12], ⟨123, true, (305383/1000000)⟩⟩, ⟨.polynomial 51, [38], ⟨134, false, (862543/1000000)⟩⟩]
def state20 : List Endpoint := [⟨134, false, (862543/1000000)⟩, ⟨123, true, (305383/1000000)⟩, ⟨357, true, (48917/250000)⟩, ⟨189, true, (195911/500000)⟩, ⟨156, true, (335211/1000000)⟩, ⟨148, true, (178747/500000)⟩, ⟨359, false, (492951/1000000)⟩, ⟨358, true, (320413/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨134, false, (862543/1000000)⟩, ⟨123, true, (305383/1000000)⟩, ⟨357, true, (48917/250000)⟩, ⟨189, true, (195911/500000)⟩, ⟨156, true, (335211/1000000)⟩, ⟨148, true, (178747/500000)⟩, ⟨359, false, (492951/1000000)⟩, ⟨358, true, (320413/1000000)⟩, ⟨347, true, (44571/125000)⟩, ⟨134, true, (348959/500000)⟩, ⟨345, true, (87813/250000)⟩, ⟨128, true, (571357/1000000)⟩, ⟨258, true, (448531/1000000)⟩, ⟨125, true, (14947/40000)⟩, ⟨58, true, (113303/250000)⟩, ⟨58, false, (407699/500000)⟩, ⟨34, true, (526601/1000000)⟩, ⟨28, true, (433173/1000000)⟩, ⟨479, true, (195143/1000000)⟩, ⟨78, true, (190437/1000000)⟩, ⟨157, true, (20659/200000)⟩, ⟨137, true, (96927/500000)⟩, ⟨247, true, (234143/1000000)⟩, ⟨79, true, (33053/250000)⟩, ⟨37, true, (5719/25000)⟩, ⟨478, true, (85747/500000)⟩, ⟨46, true, (225937/1000000)⟩, ⟨26, true, (247173/1000000)⟩, ⟨18, true, (228461/1000000)⟩, ⟨13, true, (171219/1000000)⟩, ⟨589, true, (17049/125000)⟩, ⟨145, true, (137457/1000000)⟩, ⟨359, true, (10773/40000)⟩, ⟨36, true, (12979/62500)⟩, ⟨14, true, (149437/500000)⟩, ⟨45, true, (81299/250000)⟩, ⟨17, true, (56437/500000)⟩, ⟨456, false, (441/1600)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨39, false, (25892343163/31250000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (33646507457/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 39, 40, 43, 48, 49, 60, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [9], ⟨145, false, (151041/500000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (162187/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [48, 61, 63, 29, 16, 14], ⟨568, true, (9197/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [49, 62, 64, 30, 31, 14], ⟨168, true, (3263/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [49, 58, 65, 37, 39, 14, 56], ⟨456, true, (6999/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 59, 66, 38, 39, 14, 10], ⟨146, true, (7749/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 60, 67, 39, 70, 14, 31], ⟨467, true, (166349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 61, 68, 40, 43, 28, 54], ⟨167, true, (56589/500000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (56589/500000)⟩, ⟨467, true, (166349/1000000)⟩, ⟨146, true, (7749/20000)⟩, ⟨456, true, (6999/40000)⟩, ⟨168, true, (3263/25000)⟩, ⟨568, true, (9197/62500)⟩, ⟨135, false, (162187/250000)⟩, ⟨145, false, (151041/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [52, 61, 31, 32, 22, 15, 38], ⟨578, true, (201317/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [24, 0, 28, 72, 71, 57, 12], ⟨179, true, (63541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 28, 68, 32, 76, 44, 72], ⟨17, true, (114997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [51, 6, 66, 68, 27, 76], ⟨36, true, (107273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,4, true⟩, [52, 7, 67, 69, 52], ⟨346, false, (3873/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [53, 8, 68, 70, 22, 69], ⟨136, true, (124533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [54, 9, 69, 71, 14, 45], ⟨146, false, (487311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [55, 10, 70, 72, 13, 14], ⟨156, false, (44821/100000)⟩⟩]
def state22 : List Endpoint := [⟨156, false, (44821/100000)⟩, ⟨146, false, (487311/1000000)⟩, ⟨136, true, (124533/500000)⟩, ⟨346, false, (3873/20000)⟩, ⟨36, true, (107273/500000)⟩, ⟨17, true, (114997/1000000)⟩, ⟨179, true, (63541/500000)⟩, ⟨578, true, (201317/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [16, 10, 2, 73, 48, 67, 64], ⟨569, true, (43051/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [56, 14, 71, 72, 18, 30, 28], ⟨126, true, (4659/12500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [56, 8, 71, 39, 73, 22, 1], ⟨567, true, (73949/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [4, 11, 12, 69, 19, 6], ⟨347, false, (133641/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [4, 12, 1, 40, 85, 49, 8], ⟨37, true, (273907/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [5, 13, 2, 41, 20, 58], ⟨457, false, (109853/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 14, 3, 42, 74, 27, 71], ⟨478, true, (45069/250000)⟩⟩, ⟨.polynomial 54, [11, 49, 80], ⟨34, true, (533483/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (533483/1000000)⟩, ⟨478, true, (45069/250000)⟩, ⟨457, false, (109853/500000)⟩, ⟨37, true, (273907/1000000)⟩, ⟨347, false, (133641/250000)⟩, ⟨567, true, (73949/500000)⟩, ⟨126, true, (4659/12500)⟩, ⟨569, true, (43051/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨34, true, (533483/1000000)⟩, ⟨478, true, (45069/250000)⟩, ⟨457, false, (109853/500000)⟩, ⟨37, true, (273907/1000000)⟩, ⟨347, false, (133641/250000)⟩, ⟨126, true, (4659/12500)⟩, ⟨146, false, (487311/1000000)⟩, ⟨136, true, (124533/500000)⟩, ⟨17, true, (114997/1000000)⟩, ⟨578, true, (201317/1000000)⟩, ⟨167, true, (56589/500000)⟩, ⟨146, true, (7749/20000)⟩, ⟨456, true, (6999/40000)⟩, ⟨168, true, (3263/25000)⟩, ⟨568, true, (9197/62500)⟩, ⟨135, false, (162187/250000)⟩, ⟨357, true, (48917/250000)⟩, ⟨359, false, (492951/1000000)⟩, ⟨28, true, (433173/1000000)⟩, ⟨78, true, (190437/1000000)⟩, ⟨345, false, (230812155819/500000000000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (269187844181/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 9, 10, 13, 15, 16, 18, 19, 20, 21, 22, 26, 30, 41, 43, 64, 65, 67, 69, 71, 72, 74, 75, 78, 79, 80, 81, 83, 84, 85, 87, 88, 90] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 100, [3, 35, 16], ⟨35, true, (22503/40000)⟩⟩, ⟨.polynomial 56, [37, 9, 27], ⟨14, true, (300997/1000000)⟩⟩, ⟨.polynomial 57, [37, 21, 11], ⟨58, true, (242377/500000)⟩⟩, ⟨.polynomial 60, [8, 35, 16], ⟨128, true, (7453/12500)⟩⟩, ⟨.polynomial 1, [35, 33, 16], ⟨345, true, (14439/40000)⟩⟩, ⟨.polynomial 62, [36, 12, 16], ⟨134, true, (182379/250000)⟩⟩, ⟨.polynomial 2, [35, 34, 20], ⟨358, true, (10411/31250)⟩⟩, ⟨.polynomial 65, [33, 8, 31], ⟨148, true, (91569/250000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (91569/250000)⟩, ⟨358, true, (10411/31250)⟩, ⟨134, true, (182379/250000)⟩, ⟨345, true, (14439/40000)⟩, ⟨128, true, (7453/12500)⟩, ⟨58, true, (242377/500000)⟩, ⟨14, true, (300997/1000000)⟩, ⟨35, true, (22503/40000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [8, 37, 7, 39, 28], ⟨36, true, (110407/500000)⟩⟩, ⟨.polynomial 9, [3, 38, 40, 39, 29], ⟨136, true, (31929/125000)⟩⟩, ⟨.polynomial 72, [5, 35, 40, 37, 27], ⟨145, true, (169671/1000000)⟩⟩, ⟨.polynomial 75, [48, 3, 9, 7, 33], ⟨18, true, (243917/1000000)⟩⟩, ⟨.polynomial 101, [6, 22, 2, 38, 18], ⟨137, true, (218177/1000000)⟩⟩, ⟨.polynomial 76, [31, 5, 1, 46, 34], ⟨48, true, (272463/1000000)⟩⟩, ⟨.polynomial 17, [9, 48, 43, 0, 45, 11, 37], ⟨456, true, (186899/1000000)⟩⟩, ⟨.polynomial 80, [41, 8, 39, 10, 7, 31, 30], ⟨478, true, (209977/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (209977/1000000)⟩, ⟨456, true, (186899/1000000)⟩, ⟨48, true, (272463/1000000)⟩, ⟨137, true, (218177/1000000)⟩, ⟨18, true, (243917/1000000)⟩, ⟨145, true, (169671/1000000)⟩, ⟨136, true, (31929/125000)⟩, ⟨36, true, (110407/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (209977/1000000)⟩, ⟨456, true, (186899/1000000)⟩, ⟨137, true, (218177/1000000)⟩, ⟨145, true, (169671/1000000)⟩, ⟨36, true, (110407/500000)⟩, ⟨457, false, (109853/500000)⟩, ⟨347, false, (133641/250000)⟩, ⟨17, true, (114997/1000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 5, 7, 18, 20, 24, 39, 40, 42, 44, 45, 47, 50, 52] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [13, 12, 1], ⟨345, true, (372899/1000000)⟩⟩, ⟨.polynomial 102, [0, 6], ⟨347, true, (84053/200000)⟩⟩, ⟨.polynomial 102, [7, 8], ⟨345, false, (230081/500000)⟩⟩, ⟨.polynomial 49, [1, 0], ⟨357, true, (115611/500000)⟩⟩, ⟨.polynomial 51, [7], ⟨134, false, (830329/1000000)⟩⟩, ⟨.polynomial 52, [4], ⟨135, false, (627101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [14, 17, 20, 10, 21, 4, 6], ⟨467, true, (194123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [15, 18, 21, 11, 14, 9, 16], ⟨167, true, (117599/1000000)⟩⟩]
def state26 : List Endpoint := [⟨167, true, (117599/1000000)⟩, ⟨467, true, (194123/1000000)⟩, ⟨135, false, (627101/1000000)⟩, ⟨134, false, (830329/1000000)⟩, ⟨357, true, (115611/500000)⟩, ⟨345, false, (230081/500000)⟩, ⟨347, true, (84053/200000)⟩, ⟨345, true, (372899/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [5, 9, 20, 21, 3, 11], ⟨146, false, (92083/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 1, 2, 19, 8, 3, 21], ⟨357, false, (56557/250000)⟩⟩]
def state27 : List Endpoint := [⟨357, false, (56557/250000)⟩, ⟨146, false, (92083/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS hCFP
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  exact false_of_endpoints (index := areaIndex (3,5,7))
    (l := 6) (u := 0) (low := (115611/500000)) (high := (56557/250000))
    hstate27 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmmmppmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpmpm
