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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpppm

/-! The scalar contradiction of the CR/SH route Rppmmmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpppmm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((19225636707/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-46710488127/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2550048757/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((8391828843/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9581614193/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((923385267/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-44648453239/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((277423953/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2025714183/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb20 := (Bracket.fact (3,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb21 := (Bracket.fact (8,1,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨148, false, (697621248019/1000000000000)⟩, ⟨145, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨134, false, (869484381587/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨125, false, (414437393907/500000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨69, false, (325925142251/500000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨49, false, (193913963453/250000000000)⟩, ⟨14, false, (348879/500000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨12, false, (99541109643/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26103763867/200000000000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (54247823743/100000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133607/1000000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (71093860529/200000000000)⟩, ⟨249, true, (293415598569/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (316089256251/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (5263270401/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((5263270401/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (155954428527/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((155954428527/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (91461/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((91461/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (697621248019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((697621248019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (91461/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((91461/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (669914659813/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((669914659813/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (680984504263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((680984504263/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (457698183/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((457698183/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (812079154241/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((812079154241/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (869484381587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((869484381587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (45752176257/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((45752176257/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (216679/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((216679/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (110690563799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((110690563799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (414437393907/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((414437393907/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (216679/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((216679/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218061483287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218061483287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (128906139471/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((128906139471/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (325925142251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((325925142251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (103605866123/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((103605866123/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (193913963453/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((193913963453/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (348879/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((348879/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (125055265527/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((125055265527/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (108500172683/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((108500172683/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (866393/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((866393/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (141270347827/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((141270347827/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (28185927983/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((28185927983/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (99541109643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((99541109643/250000000000))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (26103763867/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-26103763867/200000000000))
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (54247823743/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-54247823743/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (133607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-133607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (71093860529/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-71093860529/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (293415598569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-293415598569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (316089256251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-316089256251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (67788016739/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-67788016739/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (374549568847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-374549568847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(-1,[27, 178]), (-1,[17, 278]), (1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (-1,[25, 236]), (1,[26, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (1,[157, 29]), (-1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 6 2 5 7 9
def clause : Clause := [[(1,[257, 169]), (-1,[579, 126]), (-1,[279, 156]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 1 7 0 2 4 8
def clause : Clause := [[(-1,[24, 178]), (-1,[248, 17]), (1,[48, 127]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 1 7 2 4 6 8
def clause : Clause := [[(-1,[246, 178]), (1,[468, 127]), (-1,[268, 147]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.supportPent (4,5,9,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.supportPent (4,5,9,1,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨1,0,5,6,9⟩
def clause : Clause := [[(1,[15, 169]), (-1,[16, 159]), (-1,[19, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (1,[357, 29]), (-1,[57, 239]), (-1,[37, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(-1,[24, 369]), (1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (-1,[247, 459]), (1,[249, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.1
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    signed_clause hs C152.terms (by
      have h := p.upper_area.2
      norm_num [C152.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 77, 49], ⟨36, false, (356501/1000000)⟩⟩, ⟨.polynomial 1, [13, 61, 32], ⟨127, false, (367453/1000000)⟩⟩, ⟨.polynomial 2, [98, 87, 96, 89, 30], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [95, 86, 94, 89, 24], ⟨37, true, (136367/1000000)⟩⟩, ⟨.polynomial 4, [102, 73, 100, 77, 32], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [101, 72, 99, 74, 33], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 6, [75, 70, 74, 71, 22], ⟨126, true, (151429/1000000)⟩⟩, ⟨.polynomial 7, [105, 60, 98, 78, 29], ⟨235, true, (108909/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (108909/1000000)⟩, ⟨126, true, (151429/1000000)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (136367/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨127, false, (367453/1000000)⟩, ⟨36, false, (356501/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [106, 56, 97, 80, 7], ⟨239, true, (97043/1000000)⟩⟩, ⟨.polynomial 9, [4, 65, 80, 66, 15], ⟨234, true, (109263/1000000)⟩⟩, ⟨.polynomial 10, [102, 51, 97, 66, 19], ⟨48, true, (150027/1000000)⟩⟩, ⟨.polynomial 11, [1, 54, 79, 68, 26], ⟨346, true, (6809/62500)⟩⟩, ⟨.polynomial 12, [2, 53, 81, 68, 21], ⟨248, true, (10929/100000)⟩⟩, ⟨.polynomial 13, [83, 50, 78, 57, 17], ⟨259, true, (129029/1000000)⟩⟩, ⟨.polynomial 14, [72, 51, 68, 58, 18], ⟨359, true, (34373/250000)⟩⟩, ⟨.polynomial 15, [111, 72, 102, 10, 30], ⟨13, true, (26981/250000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (26981/250000)⟩, ⟨359, true, (34373/250000)⟩, ⟨259, true, (129029/1000000)⟩, ⟨248, true, (10929/100000)⟩, ⟨346, true, (6809/62500)⟩, ⟨48, true, (150027/1000000)⟩, ⟨234, true, (109263/1000000)⟩, ⟨239, true, (97043/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 53, 79, 62, 29], ⟨149, true, (121799/1000000)⟩⟩, ⟨.polynomial 17, [86, 49, 11, 59, 20], ⟨127, true, (131597/1000000)⟩⟩, ⟨.polynomial 18, [75, 50, 70, 60, 21], ⟨137, true, (12971/100000)⟩⟩, ⟨.polynomial 19, [114, 51, 98, 80, 17], ⟨78, true, (1883/20000)⟩⟩, ⟨.polynomial 20, [81, 101, 79, 103, 80, 102, 47], ⟨789, true, (29453/250000)⟩⟩, ⟨.polynomial 21, [78, 98, 62, 111, 77, 101, 27], ⟨46, true, (7279/50000)⟩⟩, ⟨.polynomial 22, [94, 96, 70, 116, 13, 99, 44], ⟨269, true, (28073/250000)⟩⟩, ⟨.polynomial 23, [93, 100, 87, 12, 91, 105, 48], ⟨456, true, (61463/500000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (61463/500000)⟩, ⟨269, true, (28073/250000)⟩, ⟨46, true, (7279/50000)⟩, ⟨789, true, (29453/250000)⟩, ⟨78, true, (1883/20000)⟩, ⟨137, true, (12971/100000)⟩, ⟨127, true, (131597/1000000)⟩, ⟨149, true, (121799/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [72, 121, 100, 14, 113, 92, 38], ⟨36, true, (47523/500000)⟩⟩, ⟨.polynomial 25, [109, 12, 102, 95, 107, 93, 53], ⟨568, true, (62199/500000)⟩⟩, ⟨.polynomial 26, [106, 13, 103, 95, 23, 94, 54], ⟨168, true, (31291/250000)⟩⟩, ⟨.polynomial 27, [104, 93, 101, 95, 103, 14, 55], ⟨689, true, (60671/500000)⟩⟩, ⟨.polynomial 28, [61, 18, 76, 97, 79, 96, 42], ⟨136, true, (17447/125000)⟩⟩, ⟨.polynomial 29, [117, 89, 112, 95, 115, 15, 53], ⟨457, true, (57721/500000)⟩⟩, ⟨.polynomial 30, [113, 89, 10, 16, 112, 90, 54], ⟨578, true, (29859/250000)⟩⟩, ⟨.polynomial 31, [74, 91, 65, 97, 73, 8, 43], ⟨467, true, (23011/200000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (23011/200000)⟩, ⟨578, true, (29859/250000)⟩, ⟨457, true, (57721/500000)⟩, ⟨136, true, (17447/125000)⟩, ⟨689, true, (60671/500000)⟩, ⟨168, true, (31291/250000)⟩, ⟨568, true, (62199/500000)⟩, ⟨36, true, (47523/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [74, 91, 64, 98, 73, 92, 44], ⟨478, true, (35767/250000)⟩⟩, ⟨.polynomial 33, [93, 30, 108, 27, 126, 65, 33], ⟨27, true, (24649/250000)⟩⟩, ⟨.polynomial 34, [22, 64, 82, 75, 89, 7, 40], ⟨469, true, (2094/15625)⟩⟩, ⟨.polynomial 35, [25, 69, 104, 85, 30, 3, 44], ⟨267, true, (99953/1000000)⟩⟩, ⟨.polynomial 36, [105, 113, 123, 98, 132, 76, 64], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 37, [27, 70, 106, 85, 32, 2, 46], ⟨269, true, (125639/1000000)⟩⟩, ⟨.polynomial 38, [130, 70, 125, 85, 22, 5, 47], ⟨78, true, (29469/200000)⟩⟩, ⟨.polynomial 39, [137, 75, 31, 114, 130, 99, 66], ⟨379, true, (50153/500000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (50153/500000)⟩, ⟨78, true, (29469/200000)⟩, ⟨269, true, (125639/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (99953/1000000)⟩, ⟨469, true, (2094/15625)⟩, ⟨27, true, (24649/250000)⟩, ⟨478, true, (35767/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨379, true, (50153/500000)⟩, ⟨78, true, (29469/200000)⟩, ⟨269, true, (125639/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (99953/1000000)⟩, ⟨469, true, (2094/15625)⟩, ⟨27, true, (24649/250000)⟩, ⟨478, true, (35767/250000)⟩, ⟨467, true, (23011/200000)⟩, ⟨578, true, (29859/250000)⟩, ⟨457, true, (57721/500000)⟩, ⟨136, true, (17447/125000)⟩, ⟨689, true, (60671/500000)⟩, ⟨568, true, (62199/500000)⟩, ⟨36, true, (47523/500000)⟩, ⟨456, true, (61463/500000)⟩, ⟨46, true, (7279/50000)⟩, ⟨789, true, (29453/250000)⟩, ⟨137, true, (12971/100000)⟩, ⟨127, true, (131597/1000000)⟩, ⟨149, true, (121799/1000000)⟩, ⟨359, true, (34373/250000)⟩, ⟨259, true, (129029/1000000)⟩, ⟨248, true, (10929/100000)⟩, ⟨346, true, (6809/62500)⟩, ⟨234, true, (109263/1000000)⟩, ⟨235, true, (108909/1000000)⟩, ⟨126, true, (151429/1000000)⟩, ⟨37, true, (136367/1000000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨148, false, (697621248019/1000000000000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨125, false, (414437393907/500000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨69, false, (325925142251/500000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨49, false, (193913963453/250000000000)⟩, ⟨14, false, (348879/500000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨12, false, (99541109643/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26103763867/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (54247823743/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133607/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (71093860529/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 36, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 90, 94, 96, 97, 98, 100, 102, 104, 105, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 123, 126, 127, 131, 132, 134, 136, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83, 57, 69, 77, 82, 61, 40], ⟨479, true, (24763/200000)⟩⟩, ⟨.polynomial 41, [7, 87, 78], ⟨29, true, (71149/250000)⟩⟩, ⟨.polynomial 42, [16, 90, 73], ⟨38, true, (140523/500000)⟩⟩, ⟨.polynomial 43, [31, 89, 3], ⟨39, true, (329673/1000000)⟩⟩, ⟨.polynomial 44, [96, 95, 14], ⟨45, true, (150721/500000)⟩⟩, ⟨.polynomial 45, [97, 91, 4], ⟨49, true, (61963/200000)⟩⟩, ⟨.polynomial 46, [97, 7, 15], ⟨58, true, (359781/1000000)⟩⟩, ⟨.polynomial 47, [8, 93, 24], ⟨89, true, (358157/1000000)⟩⟩]
def state5 : List Endpoint := [⟨89, true, (358157/1000000)⟩, ⟨58, true, (359781/1000000)⟩, ⟨49, true, (61963/200000)⟩, ⟨45, true, (150721/500000)⟩, ⟨39, true, (329673/1000000)⟩, ⟨38, true, (140523/500000)⟩, ⟨29, true, (71149/250000)⟩, ⟨479, true, (24763/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [89, 87, 23], ⟨245, true, (154463/500000)⟩⟩, ⟨.polynomial 49, [90, 13, 17], ⟨247, true, (38501/125000)⟩⟩, ⟨.polynomial 50, [89, 88, 23], ⟨258, true, (155199/500000)⟩⟩, ⟨.polynomial 51, [30, 88, 68], ⟨129, true, (317597/1000000)⟩⟩, ⟨.polynomial 52, [16, 90, 68], ⟨278, true, (285953/1000000)⟩⟩, ⟨.polynomial 53, [91, 15, 25], ⟨289, true, (339981/1000000)⟩⟩, ⟨.polynomial 54, [38, 86, 22], ⟨347, true, (316999/1000000)⟩⟩, ⟨.polynomial 55, [39, 85, 20], ⟨349, true, (8399/25000)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (8399/25000)⟩, ⟨347, true, (316999/1000000)⟩, ⟨289, true, (339981/1000000)⟩, ⟨278, true, (285953/1000000)⟩, ⟨129, true, (317597/1000000)⟩, ⟨258, true, (155199/500000)⟩, ⟨247, true, (38501/125000)⟩, ⟨245, true, (154463/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [27, 87, 19], ⟨138, true, (188127/500000)⟩⟩, ⟨.polynomial 57, [88, 87, 29], ⟨389, true, (153671/500000)⟩⟩, ⟨.polynomial 58, [84, 25, 76], ⟨148, true, (82267/250000)⟩⟩, ⟨.polynomial 59, [82, 28, 77], ⟨158, true, (76359/250000)⟩⟩, ⟨.polynomial 60, [78, 77, 37], ⟨189, true, (75953/250000)⟩⟩, ⟨.polynomial 61, [19, 65], ⟨26, true, (25813/250000)⟩⟩, ⟨.polynomial 62, [115, 70], ⟨15, true, (10847/100000)⟩⟩, ⟨.polynomial 63, [82, 62], ⟨269, true, (64029/500000)⟩⟩]
def state7 : List Endpoint := [⟨269, true, (64029/500000)⟩, ⟨15, true, (10847/100000)⟩, ⟨26, true, (25813/250000)⟩, ⟨189, true, (75953/250000)⟩, ⟨158, true, (76359/250000)⟩, ⟨148, true, (82267/250000)⟩, ⟨389, true, (153671/500000)⟩, ⟨138, true, (188127/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [14, 67], ⟨257, true, (2279/20000)⟩⟩, ⟨.polynomial 65, [6, 54], ⟨489, true, (58719/500000)⟩⟩, ⟨.polynomial 66, [51], ⟨123, true, (109263/1000000)⟩⟩, ⟨.polynomial 67, [4], ⟨13, true, (10847/100000)⟩⟩, ⟨.polynomial 68, [97], ⟨134, false, (434741/500000)⟩⟩, ⟨.polynomial 68, [104], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 111, 46, 8, 27, 114, 104], ⟨368, true, (23669/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [85, 6, 122, 37, 120, 19, 93], ⟨179, true, (123271/1000000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (123271/1000000)⟩, ⟨368, true, (23669/200000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨13, true, (10847/100000)⟩, ⟨123, true, (109263/1000000)⟩, ⟨489, true, (58719/500000)⟩, ⟨257, true, (2279/20000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [84, 110, 120, 10, 27, 23, 100], ⟨456, true, (16301/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 111, 121, 11, 123, 52, 91], ⟨167, true, (99367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [85, 111, 120, 40, 29, 25, 101], ⟨457, true, (162841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [86, 112, 121, 41, 28, 24, 95], ⟨578, true, (34537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [85, 5, 124, 50, 129, 111, 17], ⟨146, true, (179457/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [86, 6, 125, 51, 129, 22, 44], ⟨467, true, (140171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [87, 7, 126, 52, 32, 22, 12], ⟨469, true, (39373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [88, 8, 127, 53, 31, 21], ⟨689, true, (65409/500000)⟩⟩]
def state9 : List Endpoint := [⟨689, true, (65409/500000)⟩, ⟨469, true, (39373/200000)⟩, ⟨467, true, (140171/1000000)⟩, ⟨146, true, (179457/500000)⟩, ⟨578, true, (34537/200000)⟩, ⟨457, true, (162841/1000000)⟩, ⟨167, true, (99367/1000000)⟩, ⟨456, true, (16301/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨689, true, (65409/500000)⟩, ⟨469, true, (39373/200000)⟩, ⟨467, true, (140171/1000000)⟩, ⟨146, true, (179457/500000)⟩, ⟨578, true, (34537/200000)⟩, ⟨457, true, (162841/1000000)⟩, ⟨167, true, (99367/1000000)⟩, ⟨456, true, (16301/100000)⟩, ⟨179, true, (123271/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨13, true, (10847/100000)⟩, ⟨123, true, (109263/1000000)⟩, ⟨489, true, (58719/500000)⟩, ⟨257, true, (2279/20000)⟩, ⟨269, true, (64029/500000)⟩, ⟨15, true, (10847/100000)⟩, ⟨189, true, (75953/250000)⟩, ⟨158, true, (76359/250000)⟩, ⟨148, true, (82267/250000)⟩, ⟨138, true, (188127/500000)⟩, ⟨347, true, (316999/1000000)⟩, ⟨289, true, (339981/1000000)⟩, ⟨278, true, (285953/1000000)⟩, ⟨129, true, (317597/1000000)⟩, ⟨258, true, (155199/500000)⟩, ⟨39, true, (329673/1000000)⟩, ⟨38, true, (140523/500000)⟩, ⟨29, true, (71149/250000)⟩, ⟨479, true, (24763/200000)⟩, ⟨379, true, (50153/500000)⟩, ⟨78, true, (29469/200000)⟩, ⟨168, true, (71839/500000)⟩, ⟨136, true, (17447/125000)⟩, ⟨137, true, (12971/100000)⟩, ⟨127, true, (131597/1000000)⟩, ⟨149, true, (121799/1000000)⟩, ⟨359, true, (34373/250000)⟩, ⟨259, true, (129029/1000000)⟩, ⟨248, true, (10929/100000)⟩, ⟨234, true, (109263/1000000)⟩, ⟨235, true, (108909/1000000)⟩, ⟨126, true, (151429/1000000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨148, false, (697621248019/1000000000000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨125, false, (414437393907/500000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨49, false, (193913963453/250000000000)⟩, ⟨14, false, (348879/500000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨12, false, (99541109643/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26103763867/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (54247823743/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133607/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (71093860529/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 27, 28, 29, 36, 37, 38, 39, 40, 41, 43, 51, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [61, 5, 98, 99, 105, 40, 41], ⟨237, true, (19557/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [62, 6, 99, 100, 69, 58], ⟨247, false, (580611/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [62, 78, 99, 101, 97, 77, 34], ⟨678, true, (49877/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 7, 34, 101, 65, 52], ⟨378, false, (93311/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [61, 11, 91, 93, 71, 65], ⟨56, false, (581101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [62, 12, 92, 94, 61, 84], ⟨146, false, (601699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [63, 13, 93, 95, 91, 35, 77], ⟨679, true, (48723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,2, true⟩, [63, 10, 49, 96, 75, 73], ⟨26, false, (187481/500000)⟩⟩]
def state10 : List Endpoint := [⟨26, false, (187481/500000)⟩, ⟨679, true, (48723/500000)⟩, ⟨146, false, (601699/1000000)⟩, ⟨56, false, (581101/1000000)⟩, ⟨378, false, (93311/200000)⟩, ⟨678, true, (49877/500000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨237, true, (19557/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [64, 11, 50, 97, 72, 67, 104], ⟨69, false, (596391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [65, 12, 51, 98, 49, 92], ⟨346, true, (23791/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 13, 52, 99, 101, 92, 30], ⟨368, true, (77/625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 14, 53, 100, 49, 88, 83], ⟨569, true, (4313/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [68, 15, 54, 101, 65, 57], ⟨169, false, (477751/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [66, 21, 98, 48, 66], ⟨127, false, (168591/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [67, 22, 99, 49, 106, 47, 94], ⟨367, true, (50413/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [68, 23, 100, 50, 54, 34, 28], ⟨478, true, (74079/500000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (74079/500000)⟩, ⟨367, true, (50413/500000)⟩, ⟨127, false, (168591/500000)⟩, ⟨169, false, (477751/1000000)⟩, ⟨569, true, (4313/40000)⟩, ⟨368, true, (77/625)⟩, ⟨346, true, (23791/200000)⟩, ⟨69, false, (596391/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [69, 24, 101, 51, 103, 90, 4], ⟨567, true, (127779/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [70, 25, 102, 52, 42, 35, 87], ⟨578, true, (88559/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [71, 26, 103, 53, 40, 35], ⟨789, true, (5071/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [29, 22, 52, 9, 70, 28], ⟨456, false, (363347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [30, 96, 54, 41, 30], ⟨347, false, (161693/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 97, 55, 42, 58, 98, 93], ⟨579, true, (48879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [1, 24, 7, 12, 33, 122, 119], ⟨16, true, (31337/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [73, 24, 103, 13, 35, 113, 47], ⟨126, true, (25843/125000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (25843/125000)⟩, ⟨16, true, (31337/250000)⟩, ⟨579, true, (48879/500000)⟩, ⟨347, false, (161693/250000)⟩, ⟨456, false, (363347/1000000)⟩, ⟨789, true, (5071/40000)⟩, ⟨578, true, (88559/500000)⟩, ⟨567, true, (127779/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [71, 24, 104, 13, 129, 127, 52], ⟨26, true, (19257/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [72, 25, 105, 14, 52, 51], ⟨36, true, (24911/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [73, 26, 106, 15, 25, 49, 111], ⟨267, true, (1509/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [21, 33, 29, 103, 117, 3], ⟨127, true, (36641/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [22, 34, 30, 104, 37, 8], ⟨457, false, (289983/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [75, 98, 13, 105, 39, 111], ⟨347, false, (625263/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [74, 99, 12, 103, 131, 41, 57], ⟨37, true, (180793/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [74, 12, 39, 100, 135, 134, 59], ⟨27, true, (154933/1000000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (154933/1000000)⟩, ⟨37, true, (180793/1000000)⟩, ⟨347, false, (625263/1000000)⟩, ⟨457, false, (289983/1000000)⟩, ⟨127, true, (36641/250000)⟩, ⟨267, true, (1509/12500)⟩, ⟨36, true, (24911/250000)⟩, ⟨26, true, (19257/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨27, true, (154933/1000000)⟩, ⟨37, true, (180793/1000000)⟩, ⟨347, false, (625263/1000000)⟩, ⟨457, false, (289983/1000000)⟩, ⟨127, true, (36641/250000)⟩, ⟨267, true, (1509/12500)⟩, ⟨36, true, (24911/250000)⟩, ⟨26, true, (19257/125000)⟩, ⟨126, true, (25843/125000)⟩, ⟨16, true, (31337/250000)⟩, ⟨579, true, (48879/500000)⟩, ⟨789, true, (5071/40000)⟩, ⟨578, true, (88559/500000)⟩, ⟨567, true, (127779/1000000)⟩, ⟨478, true, (74079/500000)⟩, ⟨367, true, (50413/500000)⟩, ⟨127, false, (168591/500000)⟩, ⟨169, false, (477751/1000000)⟩, ⟨368, true, (77/625)⟩, ⟨69, false, (596391/1000000)⟩, ⟨26, false, (187481/500000)⟩, ⟨679, true, (48723/500000)⟩, ⟨56, false, (581101/1000000)⟩, ⟨378, false, (93311/200000)⟩, ⟨678, true, (49877/500000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨689, true, (65409/500000)⟩, ⟨469, true, (39373/200000)⟩, ⟨467, true, (140171/1000000)⟩, ⟨146, true, (179457/500000)⟩, ⟨457, true, (162841/1000000)⟩, ⟨167, true, (99367/1000000)⟩, ⟨456, true, (16301/100000)⟩, ⟨179, true, (123271/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨123, true, (109263/1000000)⟩, ⟨257, true, (2279/20000)⟩, ⟨269, true, (64029/500000)⟩, ⟨15, true, (10847/100000)⟩, ⟨379, true, (50153/500000)⟩, ⟨78, true, (29469/200000)⟩, ⟨168, true, (71839/500000)⟩, ⟨136, true, (17447/125000)⟩, ⟨149, true, (121799/1000000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨125, false, (414437393907/500000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨14, false, (348879/500000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26103763867/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (54247823743/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133607/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (71093860529/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 44, 46, 47, 48, 62, 63, 64, 65, 68, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [45, 11, 33, 68, 9, 91, 90], ⟨67, true, (5021/40000)⟩⟩, ⟨.polynomial 69, [1, 95, 38], ⟨25, true, (361883/1000000)⟩⟩, ⟨.polynomial 70, [9, 93, 84], ⟨28, true, (42507/125000)⟩⟩, ⟨.polynomial 71, [3, 92, 84], ⟨29, true, (340933/1000000)⟩⟩, ⟨.polynomial 0, [10, 95, 22], ⟨38, true, (78961/250000)⟩⟩, ⟨.polynomial 0, [67, 96, 23], ⟨36, false, (326301/1000000)⟩⟩, ⟨.polynomial 72, [7, 95, 46], ⟨39, true, (374099/1000000)⟩⟩, ⟨.polynomial 73, [102, 101, 37], ⟨45, true, (348841/1000000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (348841/1000000)⟩, ⟨39, true, (374099/1000000)⟩, ⟨36, false, (326301/1000000)⟩, ⟨38, true, (78961/250000)⟩, ⟨29, true, (340933/1000000)⟩, ⟨28, true, (42507/125000)⟩, ⟨25, true, (361883/1000000)⟩, ⟨67, true, (5021/40000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [102, 7, 21], ⟨56, true, (5411/15625)⟩⟩, ⟨.polynomial 75, [103, 50, 21], ⟨58, true, (417463/1000000)⟩⟩, ⟨.polynomial 76, [9, 99, 31], ⟨69, true, (315971/1000000)⟩⟩, ⟨.polynomial 77, [52, 100, 22], ⟨89, true, (4589/12500)⟩⟩, ⟨.polynomial 78, [97, 95, 44], ⟨245, true, (34901/100000)⟩⟩, ⟨.polynomial 79, [70, 98, 21], ⟨146, false, (286251/500000)⟩⟩, ⟨.polynomial 80, [99, 19, 42], ⟨247, true, (353891/1000000)⟩⟩, ⟨.polynomial 81, [100, 53, 42], ⟨249, true, (417923/1000000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (417923/1000000)⟩, ⟨247, true, (353891/1000000)⟩, ⟨146, false, (286251/500000)⟩, ⟨245, true, (34901/100000)⟩, ⟨89, true, (4589/12500)⟩, ⟨69, true, (315971/1000000)⟩, ⟨58, true, (417463/1000000)⟩, ⟨56, true, (5411/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [20, 97, 49], ⟨129, true, (72567/200000)⟩⟩, ⟨.polynomial 82, [22, 99, 41], ⟨278, true, (156737/500000)⟩⟩, ⟨.polynomial 83, [100, 56, 44], ⟨289, true, (87969/250000)⟩⟩, ⟨.polynomial 84, [62, 37, 61], ⟨138, true, (203227/500000)⟩⟩, ⟨.polynomial 85, [35, 38, 44], ⟨378, true, (16189/50000)⟩⟩, ⟨.polynomial 86, [93, 35, 89], ⟨148, true, (167079/500000)⟩⟩, ⟨.polynomial 87, [92, 35, 53], ⟨156, true, (160073/500000)⟩⟩, ⟨.polynomial 88, [93, 35, 91], ⟨158, true, (181559/500000)⟩⟩]
def state16 : List Endpoint := [⟨158, true, (181559/500000)⟩, ⟨156, true, (160073/500000)⟩, ⟨148, true, (167079/500000)⟩, ⟨378, true, (16189/50000)⟩, ⟨138, true, (203227/500000)⟩, ⟨289, true, (87969/250000)⟩, ⟨278, true, (156737/500000)⟩, ⟨129, true, (72567/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [55, 57, 45], ⟨169, true, (80021/250000)⟩⟩, ⟨.polynomial 90, [125, 108, 23, 113, 45], ⟨235, true, (56411/500000)⟩⟩, ⟨.polynomial 8, [126, 102, 19, 114, 20], ⟨239, true, (133129/1000000)⟩⟩, ⟨.polynomial 91, [28, 45, 22, 42, 50], ⟨36, true, (115997/1000000)⟩⟩, ⟨.polynomial 9, [64, 106, 115, 107, 77], ⟨234, true, (109699/1000000)⟩⟩, ⟨.polynomial 11, [0, 58, 114, 108, 86], ⟨346, true, (59567/500000)⟩⟩, ⟨.polynomial 12, [1, 8, 116, 108, 65], ⟨248, true, (116389/1000000)⟩⟩, ⟨.polynomial 92, [105, 75, 104, 9, 65], ⟨489, true, (5543/40000)⟩⟩]
def state17 : List Endpoint := [⟨489, true, (5543/40000)⟩, ⟨248, true, (116389/1000000)⟩, ⟨346, true, (59567/500000)⟩, ⟨234, true, (109699/1000000)⟩, ⟨36, true, (115997/1000000)⟩, ⟨239, true, (133129/1000000)⟩, ⟨235, true, (56411/500000)⟩, ⟨169, true, (80021/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [24, 101, 71, 105, 66], ⟨59, true, (69493/500000)⟩⟩, ⟨.polynomial 13, [20, 102, 117, 106, 67], ⟨259, true, (107053/500000)⟩⟩, ⟨.polynomial 14, [114, 103, 111, 107, 68], ⟨359, true, (51369/250000)⟩⟩, ⟨.polynomial 94, [109, 104, 108, 11, 69], ⟨589, true, (2166/15625)⟩⟩, ⟨.polynomial 15, [135, 115, 132, 72, 93], ⟨13, true, (6809/62500)⟩⟩, ⟨.polynomial 16, [123, 106, 20, 112, 92], ⟨149, true, (27/200)⟩⟩, ⟨.polynomial 95, [124, 69, 46, 110, 24], ⟨127, true, (154039/1000000)⟩⟩, ⟨.polynomial 96, [24, 6, 120, 31, 23, 133, 105], ⟨479, true, (17463/100000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (17463/100000)⟩, ⟨127, true, (154039/1000000)⟩, ⟨149, true, (27/200)⟩, ⟨13, true, (6809/62500)⟩, ⟨589, true, (2166/15625)⟩, ⟨359, true, (51369/250000)⟩, ⟨259, true, (107053/500000)⟩, ⟨59, true, (69493/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨479, true, (17463/100000)⟩, ⟨127, true, (154039/1000000)⟩, ⟨149, true, (27/200)⟩, ⟨13, true, (6809/62500)⟩, ⟨589, true, (2166/15625)⟩, ⟨359, true, (51369/250000)⟩, ⟨259, true, (107053/500000)⟩, ⟨59, true, (69493/500000)⟩, ⟨489, true, (5543/40000)⟩, ⟨248, true, (116389/1000000)⟩, ⟨346, true, (59567/500000)⟩, ⟨234, true, (109699/1000000)⟩, ⟨36, true, (115997/1000000)⟩, ⟨239, true, (133129/1000000)⟩, ⟨235, true, (56411/500000)⟩, ⟨169, true, (80021/250000)⟩, ⟨156, true, (160073/500000)⟩, ⟨148, true, (167079/500000)⟩, ⟨378, true, (16189/50000)⟩, ⟨138, true, (203227/500000)⟩, ⟨289, true, (87969/250000)⟩, ⟨278, true, (156737/500000)⟩, ⟨129, true, (72567/200000)⟩, ⟨249, true, (417923/1000000)⟩, ⟨146, false, (286251/500000)⟩, ⟨245, true, (34901/100000)⟩, ⟨89, true, (4589/12500)⟩, ⟨69, true, (315971/1000000)⟩, ⟨58, true, (417463/1000000)⟩, ⟨56, true, (5411/15625)⟩, ⟨45, true, (348841/1000000)⟩, ⟨29, true, (340933/1000000)⟩, ⟨28, true, (42507/125000)⟩, ⟨67, true, (5021/40000)⟩, ⟨27, true, (154933/1000000)⟩, ⟨37, true, (180793/1000000)⟩, ⟨347, false, (625263/1000000)⟩, ⟨457, false, (289983/1000000)⟩, ⟨267, true, (1509/12500)⟩, ⟨26, true, (19257/125000)⟩, ⟨126, true, (25843/125000)⟩, ⟨16, true, (31337/250000)⟩, ⟨579, true, (48879/500000)⟩, ⟨367, true, (50413/500000)⟩, ⟨127, false, (168591/500000)⟩, ⟨169, false, (477751/1000000)⟩, ⟨368, true, (77/625)⟩, ⟨69, false, (596391/1000000)⟩, ⟨679, true, (48723/500000)⟩, ⟨56, false, (581101/1000000)⟩, ⟨378, false, (93311/200000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨146, true, (179457/500000)⟩, ⟨167, true, (99367/1000000)⟩, ⟨179, true, (123271/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨123, true, (109263/1000000)⟩, ⟨15, true, (10847/100000)⟩, ⟨78, true, (29469/200000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨14, false, (348879/500000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (54247823743/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 36, 37, 39, 40, 41, 42, 43, 45, 47, 48, 49, 50, 55, 56, 57, 58, 59, 61, 62, 63, 65, 69, 71, 73, 74, 75, 76, 79, 81, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 121, 123, 125, 126, 127, 128, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [21, 7, 20, 101, 92, 28, 80], ⟨789, true, (41709/250000)⟩⟩, ⟨.polynomial 97, [83, 105, 19, 59, 20, 102, 74], ⟨137, true, (148827/1000000)⟩⟩, ⟨.polynomial 21, [93, 100, 19, 14, 92, 43, 66], ⟨46, true, (33763/200000)⟩⟩, ⟨.polynomial 98, [86, 105, 5, 104, 89, 103, 58], ⟨79, true, (48779/500000)⟩⟩, ⟨.polynomial 22, [101, 30, 92, 36, 17, 102, 80], ⟨269, true, (36013/250000)⟩⟩, ⟨.polynomial 25, [34, 14, 103, 30, 33, 99, 86], ⟨568, true, (161721/1000000)⟩⟩, ⟨.polynomial 27, [104, 29, 32, 100, 33, 15, 87], ⟨689, true, (39777/250000)⟩⟩, ⟨.polynomial 99, [60, 18, 50, 102, 5, 101, 58], ⟨136, true, (163129/1000000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (163129/1000000)⟩, ⟨689, true, (39777/250000)⟩, ⟨568, true, (161721/1000000)⟩, ⟨269, true, (36013/250000)⟩, ⟨79, true, (48779/500000)⟩, ⟨46, true, (33763/200000)⟩, ⟨137, true, (148827/1000000)⟩, ⟨789, true, (41709/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [25, 105, 27, 102, 98, 48, 64], ⟨268, true, (101329/1000000)⟩⟩, ⟨.polynomial 101, [67, 101, 109, 15, 110, 31, 87], ⟨157, true, (112803/1000000)⟩⟩, ⟨.polynomial 102, [39, 102, 43, 16, 111, 5, 88], ⟨567, true, (64131/500000)⟩⟩, ⟨.polynomial 30, [112, 31, 70, 17, 39, 103, 89], ⟨578, true, (45611/250000)⟩⟩, ⟨.polynomial 31, [64, 104, 65, 35, 97, 7, 81], ⟨467, true, (3191/20000)⟩⟩, ⟨.polynomial 32, [98, 33, 95, 36, 30, 105, 82], ⟨478, true, (5797/31250)⟩⟩, ⟨.polynomial 103, [46, 102, 40, 111, 45, 60, 82], ⟨36, true, (124343/1000000)⟩⟩, ⟨.polynomial 104, [57, 55, 107, 31, 21, 68, 60], ⟨257, true, (37289/250000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (37289/250000)⟩, ⟨36, true, (124343/1000000)⟩, ⟨478, true, (5797/31250)⟩, ⟨467, true, (3191/20000)⟩, ⟨578, true, (45611/250000)⟩, ⟨567, true, (64131/500000)⟩, ⟨157, true, (112803/1000000)⟩, ⟨268, true, (101329/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 105, [110, 70, 11, 101, 39, 69, 60], ⟨469, true, (196893/1000000)⟩⟩, ⟨.polynomial 36, [112, 115, 120, 8, 123, 101, 98], ⟨168, true, (73523/500000)⟩⟩, ⟨.polynomial 38, [123, 100, 121, 36, 21, 4, 74], ⟨78, true, (167199/1000000)⟩⟩, ⟨.polynomial 106, [30, 73, 110, 111, 76, 19, 90], ⟨379, true, (111373/1000000)⟩⟩, ⟨.polynomial 107, [59, 118, 11], ⟨28, true, (69677/200000)⟩⟩, ⟨.polynomial 41, [55, 17, 113], ⟨29, true, (345491/1000000)⟩⟩, ⟨.polynomial 42, [7, 120, 68], ⟨38, true, (340543/1000000)⟩⟩, ⟨.polynomial 43, [58, 19, 3], ⟨39, true, (97431/250000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (97431/250000)⟩, ⟨38, true, (340543/1000000)⟩, ⟨29, true, (345491/1000000)⟩, ⟨28, true, (69677/200000)⟩, ⟨379, true, (111373/1000000)⟩, ⟨78, true, (167199/1000000)⟩, ⟨168, true, (73523/500000)⟩, ⟨469, true, (196893/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [126, 20, 24], ⟨49, true, (91297/250000)⟩⟩, ⟨.polynomial 108, [126, 58, 14], ⟨56, true, (346787/1000000)⟩⟩, ⟨.polynomial 46, [127, 7, 14], ⟨58, true, (442643/1000000)⟩⟩, ⟨.polynomial 109, [60, 23, 75], ⟨69, true, (320529/1000000)⟩⟩, ⟨.polynomial 47, [9, 24, 27], ⟨89, true, (431593/1000000)⟩⟩, ⟨.polynomial 49, [123, 67, 16], ⟨247, true, (37327/100000)⟩⟩, ⟨.polynomial 50, [123, 21, 24], ⟨258, true, (7121/20000)⟩⟩, ⟨.polynomial 51, [32, 123, 85], ⟨129, true, (37031/100000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (37031/100000)⟩, ⟨258, true, (7121/20000)⟩, ⟨247, true, (37327/100000)⟩, ⟨89, true, (431593/1000000)⟩, ⟨69, true, (320529/1000000)⟩, ⟨58, true, (442643/1000000)⟩, ⟨56, true, (346787/1000000)⟩, ⟨49, true, (91297/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 55, [42, 120, 15], ⟨349, true, (409027/1000000)⟩⟩, ⟨.polynomial 57, [79, 121, 26], ⟨389, true, (93827/250000)⟩⟩, ⟨.polynomial 58, [119, 20, 116], ⟨148, true, (23219/62500)⟩⟩, ⟨.polynomial 110, [25, 24, 88], ⟨156, true, (21277/62500)⟩⟩, ⟨.polynomial 59, [26, 24, 118], ⟨158, true, (388247/1000000)⟩⟩, ⟨.polynomial 111, [14, 87], ⟨37, true, (185233/1000000)⟩⟩, ⟨.polynomial 63, [53, 107], ⟨269, true, (29383/200000)⟩⟩, ⟨.polynomial 112, [54, 63], ⟨149, true, (28191/200000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (28191/200000)⟩, ⟨269, true, (29383/200000)⟩, ⟨37, true, (185233/1000000)⟩, ⟨158, true, (388247/1000000)⟩, ⟨156, true, (21277/62500)⟩, ⟨148, true, (23219/62500)⟩, ⟨389, true, (93827/250000)⟩, ⟨349, true, (409027/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨149, true, (28191/200000)⟩, ⟨269, true, (29383/200000)⟩, ⟨37, true, (185233/1000000)⟩, ⟨158, true, (388247/1000000)⟩, ⟨156, true, (21277/62500)⟩, ⟨148, true, (23219/62500)⟩, ⟨389, true, (93827/250000)⟩, ⟨349, true, (409027/1000000)⟩, ⟨129, true, (37031/100000)⟩, ⟨258, true, (7121/20000)⟩, ⟨247, true, (37327/100000)⟩, ⟨89, true, (431593/1000000)⟩, ⟨69, true, (320529/1000000)⟩, ⟨58, true, (442643/1000000)⟩, ⟨56, true, (346787/1000000)⟩, ⟨49, true, (91297/250000)⟩, ⟨39, true, (97431/250000)⟩, ⟨38, true, (340543/1000000)⟩, ⟨29, true, (345491/1000000)⟩, ⟨28, true, (69677/200000)⟩, ⟨379, true, (111373/1000000)⟩, ⟨78, true, (167199/1000000)⟩, ⟨168, true, (73523/500000)⟩, ⟨257, true, (37289/250000)⟩, ⟨36, true, (124343/1000000)⟩, ⟨478, true, (5797/31250)⟩, ⟨157, true, (112803/1000000)⟩, ⟨268, true, (101329/1000000)⟩, ⟨136, true, (163129/1000000)⟩, ⟨568, true, (161721/1000000)⟩, ⟨79, true, (48779/500000)⟩, ⟨46, true, (33763/200000)⟩, ⟨789, true, (41709/250000)⟩, ⟨479, true, (17463/100000)⟩, ⟨127, true, (154039/1000000)⟩, ⟨13, true, (6809/62500)⟩, ⟨589, true, (2166/15625)⟩, ⟨359, true, (51369/250000)⟩, ⟨259, true, (107053/500000)⟩, ⟨59, true, (69493/500000)⟩, ⟨489, true, (5543/40000)⟩, ⟨234, true, (109699/1000000)⟩, ⟨239, true, (133129/1000000)⟩, ⟨235, true, (56411/500000)⟩, ⟨378, true, (16189/50000)⟩, ⟨146, false, (286251/500000)⟩, ⟨245, true, (34901/100000)⟩, ⟨45, true, (348841/1000000)⟩, ⟨67, true, (5021/40000)⟩, ⟨27, true, (154933/1000000)⟩, ⟨347, false, (625263/1000000)⟩, ⟨457, false, (289983/1000000)⟩, ⟨267, true, (1509/12500)⟩, ⟨26, true, (19257/125000)⟩, ⟨126, true, (25843/125000)⟩, ⟨69, false, (596391/1000000)⟩, ⟨679, true, (48723/500000)⟩, ⟨56, false, (581101/1000000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨15, true, (10847/100000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨14, false, (348879/500000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (54247823743/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 30, 31, 32, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 51, 53, 54, 58, 64, 65, 70, 73, 74, 76, 77, 78, 79, 80, 87, 88, 89, 91, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [41], ⟨123, true, (109699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 97, 32, 54, 18, 99, 93], ⟨368, true, (31591/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [84, 25, 105, 51, 103, 10, 87], ⟨179, true, (16297/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [84, 30, 103, 56, 50, 49, 92], ⟨456, true, (181223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 31, 104, 57, 109, 101, 9], ⟨146, true, (46593/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 32, 105, 58, 109, 15, 30], ⟨467, true, (164517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [87, 33, 106, 59, 45, 44, 42], ⟨569, true, (151141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 34, 107, 60, 109, 41, 91], ⟨167, true, (103069/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (103069/1000000)⟩, ⟨569, true, (151141/1000000)⟩, ⟨467, true, (164517/1000000)⟩, ⟨146, true, (46593/125000)⟩, ⟨456, true, (181223/1000000)⟩, ⟨179, true, (16297/125000)⟩, ⟨368, true, (31591/250000)⟩, ⟨123, true, (109699/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [88, 102, 38, 57, 55, 54, 96], ⟨457, true, (22413/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [89, 103, 39, 58, 23, 104, 2], ⟨567, true, (37677/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [90, 104, 40, 59, 23, 19, 46], ⟨578, true, (56549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 9, 111, 35, 26, 18, 51], ⟨469, true, (118861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [90, 10, 112, 36, 23, 18], ⟨689, true, (41217/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [90, 4, 116, 117, 113, 99, 42], ⟨678, true, (103221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [90, 101, 116, 118, 53, 102, 99], ⟨579, true, (99129/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, true⟩, [72, 5, 63, 118, 97, 110], ⟨257, false, (10391/25000)⟩⟩]
def state25 : List Endpoint := [⟨257, false, (10391/25000)⟩, ⟨579, true, (99129/1000000)⟩, ⟨678, true, (103221/1000000)⟩, ⟨689, true, (41217/250000)⟩, ⟨469, true, (118861/500000)⟩, ⟨578, true, (56549/250000)⟩, ⟨567, true, (37677/250000)⟩, ⟨457, true, (22413/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [91, 5, 37, 119, 94, 83], ⟨378, false, (116131/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, false⟩, [72, 73, 47, 65, 125, 116, 59], ⟨237, true, (50723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [92, 14, 113, 114, 112, 51, 3], ⟨679, true, (52831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [92, 14, 73, 115, 92], ⟨126, false, (203251/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [93, 15, 74, 116, 61, 113], ⟨346, true, (120873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [94, 16, 75, 117, 92, 85], ⟨169, false, (235827/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [95, 109, 56, 32, 60, 110, 107], ⟨579, true, (13239/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [81, 17, 75, 119, 130, 128, 125], ⟨16, true, (16459/125000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (16459/125000)⟩, ⟨579, true, (13239/125000)⟩, ⟨169, false, (235827/500000)⟩, ⟨346, true, (120873/1000000)⟩, ⟨126, false, (203251/500000)⟩, ⟨679, true, (52831/500000)⟩, ⟨237, true, (50723/500000)⟩, ⟨378, false, (116131/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [82, 18, 76, 120, 122, 116, 68], ⟨368, true, (25993/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [96, 22, 119, 59, 96], ⟨127, false, (330077/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [97, 23, 120, 60, 69, 117, 63], ⟨357, true, (210807/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [98, 24, 121, 61, 126, 55, 117], ⟨367, true, (6549/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [99, 25, 122, 62, 123, 32, 21], ⟨567, true, (150759/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [100, 26, 123, 63, 38, 32, 65], ⟨578, true, (57947/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [80, 24, 2, 9, 29, 127, 64], ⟨126, true, (21619/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [81, 25, 3, 10, 100, 82], ⟨456, false, (348461/1000000)⟩⟩]
def state27 : List Endpoint := [⟨456, false, (348461/1000000)⟩, ⟨126, true, (21619/100000)⟩, ⟨578, true, (57947/250000)⟩, ⟨567, true, (150759/1000000)⟩, ⟨367, true, (6549/62500)⟩, ⟨357, true, (210807/1000000)⟩, ⟨127, false, (330077/1000000)⟩, ⟨368, true, (25993/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨456, false, (348461/1000000)⟩, ⟨126, true, (21619/100000)⟩, ⟨578, true, (57947/250000)⟩, ⟨567, true, (150759/1000000)⟩, ⟨367, true, (6549/62500)⟩, ⟨357, true, (210807/1000000)⟩, ⟨127, false, (330077/1000000)⟩, ⟨368, true, (25993/200000)⟩, ⟨16, true, (16459/125000)⟩, ⟨579, true, (13239/125000)⟩, ⟨169, false, (235827/500000)⟩, ⟨346, true, (120873/1000000)⟩, ⟨126, false, (203251/500000)⟩, ⟨679, true, (52831/500000)⟩, ⟨237, true, (50723/500000)⟩, ⟨378, false, (116131/250000)⟩, ⟨257, false, (10391/25000)⟩, ⟨678, true, (103221/1000000)⟩, ⟨689, true, (41217/250000)⟩, ⟨469, true, (118861/500000)⟩, ⟨457, true, (22413/125000)⟩, ⟨167, true, (103069/1000000)⟩, ⟨467, true, (164517/1000000)⟩, ⟨146, true, (46593/125000)⟩, ⟨456, true, (181223/1000000)⟩, ⟨179, true, (16297/125000)⟩, ⟨123, true, (109699/1000000)⟩, ⟨149, true, (28191/200000)⟩, ⟨269, true, (29383/200000)⟩, ⟨37, true, (185233/1000000)⟩, ⟨148, true, (23219/62500)⟩, ⟨247, true, (37327/100000)⟩, ⟨89, true, (431593/1000000)⟩, ⟨69, true, (320529/1000000)⟩, ⟨39, true, (97431/250000)⟩, ⟨38, true, (340543/1000000)⟩, ⟨29, true, (345491/1000000)⟩, ⟨28, true, (69677/200000)⟩, ⟨379, true, (111373/1000000)⟩, ⟨78, true, (167199/1000000)⟩, ⟨168, true, (73523/500000)⟩, ⟨257, true, (37289/250000)⟩, ⟨157, true, (112803/1000000)⟩, ⟨268, true, (101329/1000000)⟩, ⟨136, true, (163129/1000000)⟩, ⟨79, true, (48779/500000)⟩, ⟨46, true, (33763/200000)⟩, ⟨789, true, (41709/250000)⟩, ⟨13, true, (6809/62500)⟩, ⟨239, true, (133129/1000000)⟩, ⟨146, false, (286251/500000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨15, true, (10847/100000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 37, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 62, 63, 64, 67, 74, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [61, 19, 80, 11, 14, 31, 83], ⟨267, true, (127569/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [16, 18, 8, 5, 30, 36], ⟨36, true, (128641/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [60, 20, 82, 9, 99, 39, 38], ⟨26, true, (177437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [53, 24, 25, 80, 89, 4], ⟨127, true, (160061/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [54, 25, 26, 81, 56, 4], ⟨457, false, (10941/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [15, 18, 30, 26, 31, 93, 54], ⟨237, true, (10551/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [61, 53, 31, 81, 102, 43, 42], ⟨27, true, (1793/10000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [62, 54, 32, 82, 55, 42, 41], ⟨37, true, (194529/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (194529/1000000)⟩, ⟨27, true, (1793/10000)⟩, ⟨237, true, (10551/100000)⟩, ⟨457, false, (10941/40000)⟩, ⟨127, true, (160061/1000000)⟩, ⟨26, true, (177437/1000000)⟩, ⟨36, true, (128641/1000000)⟩, ⟨267, true, (127569/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [63, 55, 33, 83, 16, 97, 41], ⟨67, true, (134969/1000000)⟩⟩, ⟨.polynomial 113, [6, 55, 94], ⟨24, true, (109813/250000)⟩⟩, ⟨.polynomial 113, [84, 7, 95], ⟨46, false, (419563/1000000)⟩⟩, ⟨.polynomial 70, [8, 100, 54], ⟨28, true, (185883/500000)⟩⟩, ⟨.polynomial 71, [5, 57, 95], ⟨29, true, (184929/500000)⟩⟩, ⟨.polynomial 114, [11, 59, 24], ⟨34, true, (418329/1000000)⟩⟩, ⟨.polynomial 0, [12, 103, 21], ⟨38, true, (175803/500000)⟩⟩, ⟨.polynomial 0, [84, 104, 22], ⟨36, false, (19971/62500)⟩⟩]
def state29 : List Endpoint := [⟨36, false, (19971/62500)⟩, ⟨38, true, (175803/500000)⟩, ⟨34, true, (418329/1000000)⟩, ⟨29, true, (184929/500000)⟩, ⟨28, true, (185883/500000)⟩, ⟨46, false, (419563/1000000)⟩, ⟨24, true, (109813/250000)⟩, ⟨67, true, (134969/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [8, 61, 54], ⟨39, true, (20173/50000)⟩⟩, ⟨.polynomial 73, [110, 109, 37], ⟨45, true, (45663/125000)⟩⟩, ⟨.polynomial 74, [110, 9, 21], ⟨56, true, (47341/125000)⟩⟩, ⟨.polynomial 75, [111, 58, 21], ⟨58, true, (491987/1000000)⟩⟩, ⟨.polynomial 76, [11, 65, 33], ⟨69, true, (338189/1000000)⟩⟩, ⟨.polynomial 78, [106, 105, 45], ⟨245, true, (367223/1000000)⟩⟩, ⟨.polynomial 79, [88, 107, 23], ⟨146, false, (35191/62500)⟩⟩, ⟨.polynomial 80, [108, 22, 45], ⟨247, true, (192543/500000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (192543/500000)⟩, ⟨146, false, (35191/62500)⟩, ⟨245, true, (367223/1000000)⟩, ⟨69, true, (338189/1000000)⟩, ⟨58, true, (491987/1000000)⟩, ⟨56, true, (47341/125000)⟩, ⟨45, true, (45663/125000)⟩, ⟨39, true, (20173/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 81, [109, 52, 43], ⟨249, true, (477637/1000000)⟩⟩, ⟨.polynomial 115, [66, 21, 67], ⟨125, true, (21101/50000)⟩⟩, ⟨.polynomial 1, [22, 109, 51], ⟨129, true, (383437/1000000)⟩⟩, ⟨.polynomial 82, [26, 70, 44], ⟨278, true, (332119/1000000)⟩⟩, ⟨.polynomial 83, [71, 56, 46], ⟨289, true, (51639/125000)⟩⟩, ⟨.polynomial 116, [40, 33, 51], ⟨347, true, (195087/500000)⟩⟩, ⟨.polynomial 84, [74, 37, 70], ⟨138, true, (22007/50000)⟩⟩, ⟨.polynomial 85, [35, 38, 48], ⟨378, true, (33797/100000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (33797/100000)⟩, ⟨138, true, (22007/50000)⟩, ⟨347, true, (195087/500000)⟩, ⟨289, true, (51639/125000)⟩, ⟨278, true, (332119/1000000)⟩, ⟨129, true, (383437/1000000)⟩, ⟨125, true, (21101/50000)⟩, ⟨249, true, (477637/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 87, [74, 35, 53], ⟨156, true, (366631/1000000)⟩⟩, ⟨.polynomial 88, [75, 35, 108], ⟨158, true, (437591/1000000)⟩⟩, ⟨.polynomial 8, [131, 114, 17, 122, 18], ⟨239, true, (144493/1000000)⟩⟩, ⟨.polynomial 91, [27, 42, 20, 39, 50], ⟨36, true, (66869/500000)⟩⟩, ⟨.polynomial 9, [62, 117, 123, 118, 95], ⟨234, true, (54879/500000)⟩⟩, ⟨.polynomial 12, [0, 67, 123, 118, 90], ⟨248, true, (60563/500000)⟩⟩, ⟨.polynomial 117, [16, 65, 124, 116, 103], ⟨145, true, (134189/1000000)⟩⟩, ⟨.polynomial 92, [118, 66, 117, 69, 91], ⟨489, true, (155747/1000000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (155747/1000000)⟩, ⟨145, true, (134189/1000000)⟩, ⟨248, true, (60563/500000)⟩, ⟨234, true, (54879/500000)⟩, ⟨36, true, (66869/500000)⟩, ⟨239, true, (144493/1000000)⟩, ⟨158, true, (437591/1000000)⟩, ⟨156, true, (366631/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨489, true, (155747/1000000)⟩, ⟨145, true, (134189/1000000)⟩, ⟨248, true, (60563/500000)⟩, ⟨234, true, (54879/500000)⟩, ⟨36, true, (66869/500000)⟩, ⟨239, true, (144493/1000000)⟩, ⟨158, true, (437591/1000000)⟩, ⟨156, true, (366631/1000000)⟩, ⟨378, true, (33797/100000)⟩, ⟨138, true, (22007/50000)⟩, ⟨347, true, (195087/500000)⟩, ⟨289, true, (51639/125000)⟩, ⟨278, true, (332119/1000000)⟩, ⟨129, true, (383437/1000000)⟩, ⟨125, true, (21101/50000)⟩, ⟨249, true, (477637/1000000)⟩, ⟨247, true, (192543/500000)⟩, ⟨146, false, (35191/62500)⟩, ⟨245, true, (367223/1000000)⟩, ⟨69, true, (338189/1000000)⟩, ⟨58, true, (491987/1000000)⟩, ⟨56, true, (47341/125000)⟩, ⟨45, true, (45663/125000)⟩, ⟨34, true, (418329/1000000)⟩, ⟨29, true, (184929/500000)⟩, ⟨28, true, (185883/500000)⟩, ⟨46, false, (419563/1000000)⟩, ⟨24, true, (109813/250000)⟩, ⟨237, true, (10551/100000)⟩, ⟨457, false, (10941/40000)⟩, ⟨26, true, (177437/1000000)⟩, ⟨267, true, (127569/1000000)⟩, ⟨456, false, (348461/1000000)⟩, ⟨126, true, (21619/100000)⟩, ⟨578, true, (57947/250000)⟩, ⟨367, true, (6549/62500)⟩, ⟨357, true, (210807/1000000)⟩, ⟨127, false, (330077/1000000)⟩, ⟨368, true, (25993/200000)⟩, ⟨16, true, (16459/125000)⟩, ⟨579, true, (13239/125000)⟩, ⟨169, false, (235827/500000)⟩, ⟨126, false, (203251/500000)⟩, ⟨257, false, (10391/25000)⟩, ⟨469, true, (118861/500000)⟩, ⟨167, true, (103069/1000000)⟩, ⟨146, true, (46593/125000)⟩, ⟨456, true, (181223/1000000)⟩, ⟨179, true, (16297/125000)⟩, ⟨123, true, (109699/1000000)⟩, ⟨149, true, (28191/200000)⟩, ⟨148, true, (23219/62500)⟩, ⟨89, true, (431593/1000000)⟩, ⟨257, true, (37289/250000)⟩, ⟨136, true, (163129/1000000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (434741/500000)⟩, ⟨15, true, (10847/100000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 34, 35, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 56, 59, 61, 63, 64, 65, 66, 67, 70, 72, 81, 84, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 93, [22, 80, 58, 82, 56], ⟨59, true, (14399/100000)⟩⟩, ⟨.polynomial 13, [19, 81, 15, 83, 57], ⟨259, true, (239867/1000000)⟩⟩, ⟨.polynomial 118, [49, 82, 84, 9, 58], ⟨569, true, (20813/125000)⟩⟩, ⟨.polynomial 94, [86, 83, 85, 9, 59], ⟨589, true, (80629/500000)⟩⟩, ⟨.polynomial 15, [104, 90, 102, 53, 74], ⟨13, true, (109083/1000000)⟩⟩, ⟨.polynomial 95, [95, 50, 38, 86, 22], ⟨127, true, (81373/500000)⟩⟩, ⟨.polynomial 119, [98, 52, 95, 60, 48], ⟨346, true, (122597/1000000)⟩⟩, ⟨.polynomial 120, [104, 60, 103, 23, 36], ⟨27, true, (36329/200000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (36329/200000)⟩, ⟨346, true, (122597/1000000)⟩, ⟨127, true, (81373/500000)⟩, ⟨13, true, (109083/1000000)⟩, ⟨589, true, (80629/500000)⟩, ⟨569, true, (20813/125000)⟩, ⟨259, true, (239867/1000000)⟩, ⟨59, true, (14399/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 121, [105, 44, 104, 18, 37], ⟨37, true, (12771/62500)⟩⟩, ⟨.polynomial 96, [25, 8, 96, 31, 24, 105, 86], ⟨479, true, (193973/1000000)⟩⟩, ⟨.polynomial 20, [22, 9, 21, 106, 97, 30, 87], ⟨789, true, (95649/500000)⟩⟩, ⟨.polynomial 97, [90, 110, 19, 69, 20, 107, 82], ⟨137, true, (154463/1000000)⟩⟩, ⟨.polynomial 21, [98, 105, 63, 16, 97, 51, 75], ⟨46, true, (92859/500000)⟩⟩, ⟨.polynomial 98, [93, 110, 63, 109, 95, 108, 69], ⟨79, true, (12421/125000)⟩⟩, ⟨.polynomial 22, [106, 66, 98, 39, 19, 107, 87], ⟨269, true, (20311/125000)⟩⟩, ⟨.polynomial 25, [36, 17, 108, 33, 35, 104, 93], ⟨568, true, (18229/100000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (18229/100000)⟩, ⟨269, true, (20311/125000)⟩, ⟨79, true, (12421/125000)⟩, ⟨46, true, (92859/500000)⟩, ⟨137, true, (154463/1000000)⟩, ⟨789, true, (95649/500000)⟩, ⟨479, true, (193973/1000000)⟩, ⟨37, true, (12771/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [109, 31, 68, 105, 35, 18, 94], ⟨689, true, (36383/200000)⟩⟩, ⟨.polynomial 99, [62, 20, 52, 107, 5, 106, 72], ⟨136, true, (2648/15625)⟩⟩, ⟨.polynomial 100, [69, 110, 27, 107, 103, 51, 75], ⟨268, true, (109937/1000000)⟩⟩, ⟨.polynomial 122, [20, 106, 99, 35, 101, 13, 62], ⟨149, true, (152603/1000000)⟩⟩, ⟨.polynomial 101, [78, 107, 115, 18, 116, 33, 95], ⟨157, true, (120433/1000000)⟩⟩, ⟨.polynomial 31, [67, 108, 66, 36, 102, 6, 89], ⟨467, true, (22361/125000)⟩⟩, ⟨.polynomial 32, [103, 33, 101, 37, 73, 109, 90], ⟨478, true, (212103/1000000)⟩⟩, ⟨.polynomial 103, [48, 107, 75, 115, 47, 61, 90], ⟨36, true, (70831/500000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (70831/500000)⟩, ⟨478, true, (212103/1000000)⟩, ⟨467, true, (22361/125000)⟩, ⟨157, true, (120433/1000000)⟩, ⟨149, true, (152603/1000000)⟩, ⟨268, true, (109937/1000000)⟩, ⟨136, true, (2648/15625)⟩, ⟨689, true, (36383/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 104, [64, 57, 111, 31, 22, 69, 65], ⟨257, true, (34651/200000)⟩⟩, ⟨.polynomial 123, [52, 104, 27, 120, 50, 106, 62], ⟨48, true, (262633/1000000)⟩⟩, ⟨.polynomial 124, [44, 71, 114, 107, 115, 5, 58], ⟨127, true, (165581/1000000)⟩⟩, ⟨.polynomial 125, [116, 106, 8, 108, 29, 72, 64], ⟨468, true, (19/200)⟩⟩, ⟨.polynomial 36, [118, 121, 126, 9, 128, 0, 106], ⟨168, true, (37699/250000)⟩⟩, ⟨.polynomial 38, [52, 108, 127, 37, 24, 6, 86], ⟨78, true, (89901/500000)⟩⟩, ⟨.polynomial 106, [33, 78, 116, 117, 79, 20, 100], ⟨379, true, (28699/250000)⟩⟩, ⟨.polynomial 107, [61, 124, 12], ⟨28, true, (190187/500000)⟩⟩]
def state36 : List Endpoint := [⟨28, true, (190187/500000)⟩, ⟨379, true, (28699/250000)⟩, ⟨78, true, (89901/500000)⟩, ⟨168, true, (37699/250000)⟩, ⟨468, true, (19/200)⟩, ⟨127, true, (165581/1000000)⟩, ⟨48, true, (262633/1000000)⟩, ⟨257, true, (34651/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨28, true, (190187/500000)⟩, ⟨379, true, (28699/250000)⟩, ⟨78, true, (89901/500000)⟩, ⟨168, true, (37699/250000)⟩, ⟨468, true, (19/200)⟩, ⟨127, true, (165581/1000000)⟩, ⟨48, true, (262633/1000000)⟩, ⟨257, true, (34651/200000)⟩, ⟨36, true, (70831/500000)⟩, ⟨478, true, (212103/1000000)⟩, ⟨467, true, (22361/125000)⟩, ⟨157, true, (120433/1000000)⟩, ⟨149, true, (152603/1000000)⟩, ⟨268, true, (109937/1000000)⟩, ⟨136, true, (2648/15625)⟩, ⟨689, true, (36383/200000)⟩, ⟨568, true, (18229/100000)⟩, ⟨269, true, (20311/125000)⟩, ⟨79, true, (12421/125000)⟩, ⟨46, true, (92859/500000)⟩, ⟨137, true, (154463/1000000)⟩, ⟨789, true, (95649/500000)⟩, ⟨479, true, (193973/1000000)⟩, ⟨37, true, (12771/62500)⟩, ⟨27, true, (36329/200000)⟩, ⟨346, true, (122597/1000000)⟩, ⟨13, true, (109083/1000000)⟩, ⟨589, true, (80629/500000)⟩, ⟨569, true, (20813/125000)⟩, ⟨259, true, (239867/1000000)⟩, ⟨489, true, (155747/1000000)⟩, ⟨145, true, (134189/1000000)⟩, ⟨234, true, (54879/500000)⟩, ⟨239, true, (144493/1000000)⟩, ⟨378, true, (33797/100000)⟩, ⟨146, false, (35191/62500)⟩, ⟨245, true, (367223/1000000)⟩, ⟨56, true, (47341/125000)⟩, ⟨45, true, (45663/125000)⟩, ⟨46, false, (419563/1000000)⟩, ⟨237, true, (10551/100000)⟩, ⟨457, false, (10941/40000)⟩, ⟨26, true, (177437/1000000)⟩, ⟨267, true, (127569/1000000)⟩, ⟨456, false, (348461/1000000)⟩, ⟨126, true, (21619/100000)⟩, ⟨578, true, (57947/250000)⟩, ⟨367, true, (6549/62500)⟩, ⟨368, true, (25993/200000)⟩, ⟨579, true, (13239/125000)⟩, ⟨469, true, (118861/500000)⟩, ⟨179, true, (16297/125000)⟩, ⟨247, false, (580611/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (10847/100000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 35, 37, 40, 49, 50, 53, 54, 58, 60, 61, 62, 63, 64, 65, 66, 67, 70, 72, 76, 80, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [24, 18, 83], ⟨29, true, (374013/1000000)⟩⟩, ⟨.polynomial 42, [9, 90, 49], ⟨38, true, (364627/1000000)⟩⟩, ⟨.polynomial 43, [25, 20, 3], ⟨39, true, (837/2000)⟩⟩, ⟨.polynomial 45, [96, 21, 25], ⟨49, true, (386341/1000000)⟩⟩, ⟨.polynomial 46, [96, 6, 50], ⟨58, true, (50459/100000)⟩⟩, ⟨.polynomial 47, [7, 23, 26], ⟨89, true, (117617/250000)⟩⟩, ⟨.polynomial 49, [91, 49, 16], ⟨247, true, (399457/1000000)⟩⟩, ⟨.polynomial 50, [91, 20, 23], ⟨258, true, (385227/1000000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (385227/1000000)⟩, ⟨247, true, (399457/1000000)⟩, ⟨89, true, (117617/250000)⟩, ⟨58, true, (50459/100000)⟩, ⟨49, true, (386341/1000000)⟩, ⟨39, true, (837/2000)⟩, ⟨38, true, (364627/1000000)⟩, ⟨29, true, (374013/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [13, 91, 59], ⟨129, true, (388957/1000000)⟩⟩, ⟨.polynomial 54, [34, 56, 19], ⟨347, true, (406269/1000000)⟩⟩, ⟨.polynomial 55, [35, 90, 60], ⟨349, true, (453319/1000000)⟩⟩, ⟨.polynomial 57, [59, 91, 26], ⟨389, true, (5061/12500)⟩⟩, ⟨.polynomial 58, [89, 21, 87], ⟨148, true, (398103/1000000)⟩⟩, ⟨.polynomial 59, [24, 59, 88], ⟨158, true, (445221/1000000)⟩⟩, ⟨.polynomial 126, [55, 66], ⟨245, false, (9883/15625)⟩⟩, ⟨.polynomial 127, [5, 77], ⟨357, true, (224571/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (224571/1000000)⟩, ⟨245, false, (9883/15625)⟩, ⟨158, true, (445221/1000000)⟩, ⟨148, true, (398103/1000000)⟩, ⟨389, true, (5061/12500)⟩, ⟨349, true, (453319/1000000)⟩, ⟨347, true, (406269/1000000)⟩, ⟨129, true, (388957/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [48], ⟨123, true, (54879/500000)⟩⟩, ⟨.polynomial 68, [48], ⟨134, false, (865811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, false⟩, [91, 25, 110, 42, 57, 103, 62], ⟨467, false, (331761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [92, 26, 111, 43, 109, 10, 95], ⟨179, true, (132889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [92, 33, 109, 62, 58, 56, 99], ⟨456, true, (38269/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [93, 34, 110, 63, 115, 107, 8], ⟨146, true, (192477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [94, 35, 111, 64, 115, 15, 31], ⟨467, true, (181047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 36, 112, 65, 114, 28, 98], ⟨167, true, (52487/500000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (52487/500000)⟩, ⟨467, true, (181047/1000000)⟩, ⟨146, true, (192477/500000)⟩, ⟨456, true, (38269/200000)⟩, ⟨179, true, (132889/1000000)⟩, ⟨467, false, (331761/1000000)⟩, ⟨134, false, (865811/1000000)⟩, ⟨123, true, (54879/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [95, 107, 42, 48, 62, 60, 102], ⟨457, true, (46509/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [96, 108, 43, 49, 62, 109, 53], ⟨567, true, (40913/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [97, 109, 44, 50, 21, 18, 53], ⟨578, true, (257147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [96, 75, 116, 35, 23, 16, 57], ⟨469, true, (262001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [97, 76, 117, 36, 22, 16], ⟨689, true, (45529/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [97, 4, 121, 122, 103, 14], ⟨247, false, (578823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [98, 5, 122, 123, 119, 34, 46], ⟨678, true, (106577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [98, 4, 33, 123, 100, 91], ⟨378, false, (231617/500000)⟩⟩]
def state40 : List Endpoint := [⟨378, false, (231617/500000)⟩, ⟨678, true, (106577/1000000)⟩, ⟨247, false, (578823/1000000)⟩, ⟨689, true, (45529/250000)⟩, ⟨469, true, (262001/1000000)⟩, ⟨578, true, (257147/1000000)⟩, ⟨567, true, (40913/250000)⟩, ⟨457, true, (46509/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [17, 11, 116, 117, 115, 54, 81], ⟨679, true, (6859/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [99, 11, 78, 118, 99], ⟨126, false, (98573/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [100, 12, 79, 119, 99, 25], ⟨269, false, (175161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [101, 13, 80, 120, 99, 92], ⟨169, false, (470613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [102, 113, 41, 29, 65, 114, 112], ⟨579, true, (108659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 14, 80, 122, 132, 131, 128], ⟨16, true, (133993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [8, 15, 81, 123, 125, 119, 72], ⟨368, true, (132359/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [103, 19, 122, 44, 103], ⟨127, false, (81891/250000)⟩⟩]
def state41 : List Endpoint := [⟨127, false, (81891/250000)⟩, ⟨368, true, (132359/1000000)⟩, ⟨16, true, (133993/1000000)⟩, ⟨579, true, (108659/1000000)⟩, ⟨169, false, (470613/1000000)⟩, ⟨269, false, (175161/500000)⟩, ⟨126, false, (98573/250000)⟩, ⟨679, true, (6859/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, false, (81891/250000)⟩, ⟨368, true, (132359/1000000)⟩, ⟨16, true, (133993/1000000)⟩, ⟨579, true, (108659/1000000)⟩, ⟨169, false, (470613/1000000)⟩, ⟨269, false, (175161/500000)⟩, ⟨126, false, (98573/250000)⟩, ⟨679, true, (6859/62500)⟩, ⟨378, false, (231617/500000)⟩, ⟨678, true, (106577/1000000)⟩, ⟨247, false, (578823/1000000)⟩, ⟨689, true, (45529/250000)⟩, ⟨469, true, (262001/1000000)⟩, ⟨567, true, (40913/250000)⟩, ⟨457, true, (46509/250000)⟩, ⟨167, true, (52487/500000)⟩, ⟨467, true, (181047/1000000)⟩, ⟨146, true, (192477/500000)⟩, ⟨456, true, (38269/200000)⟩, ⟨179, true, (132889/1000000)⟩, ⟨467, false, (331761/1000000)⟩, ⟨134, false, (865811/1000000)⟩, ⟨123, true, (54879/500000)⟩, ⟨357, true, (224571/1000000)⟩, ⟨158, true, (445221/1000000)⟩, ⟨148, true, (398103/1000000)⟩, ⟨347, true, (406269/1000000)⟩, ⟨258, true, (385227/1000000)⟩, ⟨247, true, (399457/1000000)⟩, ⟨89, true, (117617/250000)⟩, ⟨39, true, (837/2000)⟩, ⟨38, true, (364627/1000000)⟩, ⟨29, true, (374013/1000000)⟩, ⟨28, true, (190187/500000)⟩, ⟨379, true, (28699/250000)⟩, ⟨78, true, (89901/500000)⟩, ⟨168, true, (37699/250000)⟩, ⟨127, true, (165581/1000000)⟩, ⟨48, true, (262633/1000000)⟩, ⟨257, true, (34651/200000)⟩, ⟨157, true, (120433/1000000)⟩, ⟨149, true, (152603/1000000)⟩, ⟨268, true, (109937/1000000)⟩, ⟨136, true, (2648/15625)⟩, ⟨269, true, (20311/125000)⟩, ⟨79, true, (12421/125000)⟩, ⟨46, true, (92859/500000)⟩, ⟨137, true, (154463/1000000)⟩, ⟨789, true, (95649/500000)⟩, ⟨479, true, (193973/1000000)⟩, ⟨37, true, (12771/62500)⟩, ⟨346, true, (122597/1000000)⟩, ⟨13, true, (109083/1000000)⟩, ⟨589, true, (80629/500000)⟩, ⟨239, true, (144493/1000000)⟩, ⟨146, false, (35191/62500)⟩, ⟨56, true, (47341/125000)⟩, ⟨237, true, (10551/100000)⟩, ⟨457, false, (10941/40000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (10847/100000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 73, 75, 77, 80, 81, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [70, 19, 88, 37, 93, 43, 85], ⟨367, true, (2117/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [71, 20, 89, 38, 28, 25, 54], ⟨578, true, (1051/4000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [23, 84, 49, 28, 23], ⟨347, false, (154587/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 19, 2, 54, 25, 94, 40], ⟨126, true, (220837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 20, 3, 55, 72, 62], ⟨456, false, (342723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [72, 17, 90, 56, 62, 33, 93], ⟨267, true, (132131/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [14, 15, 7, 5, 56, 37], ⟨36, true, (70851/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [71, 18, 92, 8, 108, 40, 39], ⟨26, true, (37683/200000)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (37683/200000)⟩, ⟨36, true, (70851/500000)⟩, ⟨267, true, (132131/1000000)⟩, ⟨456, false, (342723/1000000)⟩, ⟨126, true, (220837/1000000)⟩, ⟨347, false, (154587/250000)⟩, ⟨578, true, (1051/4000)⟩, ⟨367, true, (2117/20000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [63, 23, 24, 90, 99, 4], ⟨127, true, (82931/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [64, 24, 25, 91, 68, 4], ⟨457, false, (267019/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [72, 90, 8, 50, 66, 12, 104], ⟨67, true, (14089/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [15, 18, 30, 26, 33, 104, 65], ⟨237, true, (108393/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [73, 60, 31, 92, 64, 43, 42], ⟨37, true, (204437/1000000)⟩⟩, ⟨.polynomial 113, [5, 59, 103], ⟨24, true, (467133/1000000)⟩⟩, ⟨.polynomial 113, [93, 6, 104], ⟨46, false, (81717/200000)⟩⟩, ⟨.polynomial 70, [7, 109, 57], ⟨28, true, (48919/125000)⟩⟩]
def state43 : List Endpoint := [⟨28, true, (48919/125000)⟩, ⟨46, false, (81717/200000)⟩, ⟨24, true, (467133/1000000)⟩, ⟨37, true, (204437/1000000)⟩, ⟨237, true, (108393/1000000)⟩, ⟨67, true, (14089/100000)⟩, ⟨457, false, (267019/1000000)⟩, ⟨127, true, (82931/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 114, [9, 62, 67], ⟨34, true, (450017/1000000)⟩⟩, ⟨.polynomial 0, [91, 111, 18], ⟨36, false, (158571/500000)⟩⟩, ⟨.polynomial 72, [5, 63, 52], ⟨39, true, (418601/1000000)⟩⟩, ⟨.polynomial 73, [117, 116, 33], ⟨45, true, (93009/250000)⟩⟩, ⟨.polynomial 74, [117, 9, 33], ⟨56, true, (198771/500000)⟩⟩, ⟨.polynomial 75, [118, 56, 19], ⟨58, true, (8368/15625)⟩⟩, ⟨.polynomial 76, [11, 67, 29], ⟨69, true, (175001/500000)⟩⟩, ⟨.polynomial 78, [113, 112, 41], ⟨245, true, (75469/200000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (75469/200000)⟩, ⟨69, true, (175001/500000)⟩, ⟨58, true, (8368/15625)⟩, ⟨56, true, (198771/500000)⟩, ⟨45, true, (93009/250000)⟩, ⟨39, true, (418601/1000000)⟩, ⟨36, false, (158571/500000)⟩, ⟨34, true, (450017/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨245, true, (75469/200000)⟩, ⟨69, true, (175001/500000)⟩, ⟨58, true, (8368/15625)⟩, ⟨56, true, (198771/500000)⟩, ⟨45, true, (93009/250000)⟩, ⟨39, true, (418601/1000000)⟩, ⟨36, false, (158571/500000)⟩, ⟨34, true, (450017/1000000)⟩, ⟨28, true, (48919/125000)⟩, ⟨46, false, (81717/200000)⟩, ⟨24, true, (467133/1000000)⟩, ⟨237, true, (108393/1000000)⟩, ⟨457, false, (267019/1000000)⟩, ⟨127, true, (82931/500000)⟩, ⟨26, true, (37683/200000)⟩, ⟨267, true, (132131/1000000)⟩, ⟨456, false, (342723/1000000)⟩, ⟨126, true, (220837/1000000)⟩, ⟨578, true, (1051/4000)⟩, ⟨367, true, (2117/20000)⟩, ⟨127, false, (81891/250000)⟩, ⟨368, true, (132359/1000000)⟩, ⟨16, true, (133993/1000000)⟩, ⟨579, true, (108659/1000000)⟩, ⟨169, false, (470613/1000000)⟩, ⟨269, false, (175161/500000)⟩, ⟨126, false, (98573/250000)⟩, ⟨678, true, (106577/1000000)⟩, ⟨247, false, (578823/1000000)⟩, ⟨689, true, (45529/250000)⟩, ⟨469, true, (262001/1000000)⟩, ⟨567, true, (40913/250000)⟩, ⟨167, true, (52487/500000)⟩, ⟨467, true, (181047/1000000)⟩, ⟨146, true, (192477/500000)⟩, ⟨456, true, (38269/200000)⟩, ⟨179, true, (132889/1000000)⟩, ⟨467, false, (331761/1000000)⟩, ⟨134, false, (865811/1000000)⟩, ⟨123, true, (54879/500000)⟩, ⟨357, true, (224571/1000000)⟩, ⟨148, true, (398103/1000000)⟩, ⟨89, true, (117617/250000)⟩, ⟨168, true, (37699/250000)⟩, ⟨48, true, (262633/1000000)⟩, ⟨257, true, (34651/200000)⟩, ⟨157, true, (120433/1000000)⟩, ⟨149, true, (152603/1000000)⟩, ⟨268, true, (109937/1000000)⟩, ⟨136, true, (2648/15625)⟩, ⟨269, true, (20311/125000)⟩, ⟨479, true, (193973/1000000)⟩, ⟨346, true, (122597/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 53, 60, 62, 63, 64, 65, 66, 67, 68, 73, 75, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 79, [83, 17, 34], ⟨124, true, (698791/1000000)⟩⟩, ⟨.polynomial 79, [66, 84, 18], ⟨146, false, (558409/1000000)⟩⟩, ⟨.polynomial 80, [85, 17, 35], ⟨247, true, (203089/500000)⟩⟩, ⟨.polynomial 81, [86, 53, 33], ⟨249, true, (517489/1000000)⟩⟩, ⟨.polynomial 115, [49, 17, 50], ⟨125, true, (9191/20000)⟩⟩, ⟨.polynomial 1, [18, 86, 41], ⟨129, true, (391751/1000000)⟩⟩, ⟨.polynomial 82, [21, 54, 33], ⟨278, true, (69729/200000)⟩⟩, ⟨.polynomial 83, [55, 57, 36], ⟨289, true, (454541/1000000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (454541/1000000)⟩, ⟨278, true, (69729/200000)⟩, ⟨129, true, (391751/1000000)⟩, ⟨125, true, (9191/20000)⟩, ⟨249, true, (517489/1000000)⟩, ⟨247, true, (203089/500000)⟩, ⟨146, false, (558409/1000000)⟩, ⟨124, true, (698791/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 116, [60, 27, 41], ⟨347, true, (204747/500000)⟩⟩, ⟨.polynomial 84, [58, 30, 52], ⟨138, true, (452627/1000000)⟩⟩, ⟨.polynomial 85, [29, 31, 37], ⟨378, true, (172393/500000)⟩⟩, ⟨.polynomial 87, [57, 42, 43], ⟨156, true, (389059/1000000)⟩⟩, ⟨.polynomial 88, [58, 30, 85], ⟨158, true, (476183/1000000)⟩⟩, ⟨.polynomial 8, [106, 91, 18, 98, 19], ⟨239, true, (150023/1000000)⟩⟩, ⟨.polynomial 9, [53, 93, 98, 94, 72], ⟨234, true, (54883/500000)⟩⟩, ⟨.polynomial 12, [0, 56, 14, 94, 53], ⟨248, true, (12553/100000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (12553/100000)⟩, ⟨234, true, (54883/500000)⟩, ⟨239, true, (150023/1000000)⟩, ⟨158, true, (476183/1000000)⟩, ⟨156, true, (389059/1000000)⟩, ⟨378, true, (172393/500000)⟩, ⟨138, true, (452627/1000000)⟩, ⟨347, true, (204747/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 117, [16, 63, 15, 92, 80], ⟨145, true, (7071/50000)⟩⟩, ⟨.polynomial 92, [94, 64, 93, 58, 70], ⟨489, true, (167371/1000000)⟩⟩, ⟨.polynomial 128, [89, 30, 107, 18, 22], ⟨257, false, (400903/1000000)⟩⟩, ⟨.polynomial 93, [23, 93, 73, 95, 72], ⟨59, true, (36509/250000)⟩⟩, ⟨.polynomial 13, [20, 94, 15, 96, 73], ⟨259, true, (5087/20000)⟩⟩, ⟨.polynomial 118, [56, 95, 97, 9, 74], ⟨569, true, (176397/1000000)⟩⟩, ⟨.polynomial 94, [99, 96, 98, 9, 75], ⟨589, true, (86493/500000)⟩⟩, ⟨.polynomial 15, [115, 103, 114, 62, 88], ⟨13, true, (54551/500000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (54551/500000)⟩, ⟨589, true, (86493/500000)⟩, ⟨569, true, (176397/1000000)⟩, ⟨259, true, (5087/20000)⟩, ⟨59, true, (36509/250000)⟩, ⟨257, false, (400903/1000000)⟩, ⟨489, true, (167371/1000000)⟩, ⟨145, true, (7071/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 95, [23, 56, 41, 99, 22], ⟨127, true, (168143/1000000)⟩⟩, ⟨.polynomial 129, [39, 103, 26, 110, 50], ⟨36, true, (142933/1000000)⟩⟩, ⟨.polynomial 119, [111, 60, 109, 75, 52], ⟨346, true, (13077/100000)⟩⟩, ⟨.polynomial 120, [117, 72, 116, 24, 39], ⟨27, true, (20181/100000)⟩⟩, ⟨.polynomial 121, [118, 68, 117, 19, 40], ⟨37, true, (110419/500000)⟩⟩, ⟨.polynomial 130, [119, 52, 118, 80, 41], ⟨79, true, (105403/1000000)⟩⟩, ⟨.polynomial 131, [21, 62, 49, 105, 67], ⟨137, true, (159241/1000000)⟩⟩, ⟨.polynomial 96, [28, 11, 112, 35, 27, 120, 102], ⟨479, true, (102929/500000)⟩⟩]
def state48 : List Endpoint := [⟨479, true, (102929/500000)⟩, ⟨137, true, (159241/1000000)⟩, ⟨79, true, (105403/1000000)⟩, ⟨37, true, (110419/500000)⟩, ⟨27, true, (20181/100000)⟩, ⟨346, true, (13077/100000)⟩, ⟨36, true, (142933/1000000)⟩, ⟨127, true, (168143/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [25, 12, 24, 121, 113, 34, 103], ⟨789, true, (51809/250000)⟩⟩, ⟨.polynomial 21, [113, 119, 74, 7, 112, 55, 91], ⟨46, true, (39327/200000)⟩⟩, ⟨.polynomial 22, [119, 76, 112, 42, 20, 120, 101], ⟨269, true, (86729/500000)⟩⟩, ⟨.polynomial 23, [35, 121, 117, 79, 118, 37, 105], ⟨456, true, (96967/500000)⟩⟩, ⟨.polynomial 25, [39, 20, 122, 36, 38, 119, 108], ⟨568, true, (97683/500000)⟩⟩, ⟨.polynomial 27, [123, 33, 79, 120, 38, 21, 109], ⟨689, true, (98417/500000)⟩⟩, ⟨.polynomial 99, [70, 23, 57, 37, 7, 121, 66], ⟨136, true, (1083/6250)⟩⟩, ⟨.polynomial 100, [80, 124, 29, 122, 118, 56, 77], ⟨268, true, (115101/1000000)⟩⟩]
def state49 : List Endpoint := [⟨268, true, (115101/1000000)⟩, ⟨136, true, (1083/6250)⟩, ⟨689, true, (98417/500000)⟩, ⟨568, true, (97683/500000)⟩, ⟨456, true, (96967/500000)⟩, ⟨269, true, (86729/500000)⟩, ⟨46, true, (39327/200000)⟩, ⟨789, true, (51809/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨268, true, (115101/1000000)⟩, ⟨136, true, (1083/6250)⟩, ⟨689, true, (98417/500000)⟩, ⟨568, true, (97683/500000)⟩, ⟨456, true, (96967/500000)⟩, ⟨269, true, (86729/500000)⟩, ⟨46, true, (39327/200000)⟩, ⟨789, true, (51809/250000)⟩, ⟨479, true, (102929/500000)⟩, ⟨137, true, (159241/1000000)⟩, ⟨79, true, (105403/1000000)⟩, ⟨37, true, (110419/500000)⟩, ⟨27, true, (20181/100000)⟩, ⟨346, true, (13077/100000)⟩, ⟨127, true, (168143/1000000)⟩, ⟨13, true, (54551/500000)⟩, ⟨589, true, (86493/500000)⟩, ⟨569, true, (176397/1000000)⟩, ⟨259, true, (5087/20000)⟩, ⟨257, false, (400903/1000000)⟩, ⟨489, true, (167371/1000000)⟩, ⟨145, true, (7071/50000)⟩, ⟨248, true, (12553/100000)⟩, ⟨234, true, (54883/500000)⟩, ⟨239, true, (150023/1000000)⟩, ⟨156, true, (389059/1000000)⟩, ⟨378, true, (172393/500000)⟩, ⟨289, true, (454541/1000000)⟩, ⟨129, true, (391751/1000000)⟩, ⟨249, true, (517489/1000000)⟩, ⟨247, true, (203089/500000)⟩, ⟨124, true, (698791/1000000)⟩, ⟨245, true, (75469/200000)⟩, ⟨56, true, (198771/500000)⟩, ⟨45, true, (93009/250000)⟩, ⟨34, true, (450017/1000000)⟩, ⟨28, true, (48919/125000)⟩, ⟨46, false, (81717/200000)⟩, ⟨24, true, (467133/1000000)⟩, ⟨237, true, (108393/1000000)⟩, ⟨457, false, (267019/1000000)⟩, ⟨26, true, (37683/200000)⟩, ⟨267, true, (132131/1000000)⟩, ⟨456, false, (342723/1000000)⟩, ⟨126, true, (220837/1000000)⟩, ⟨578, true, (1051/4000)⟩, ⟨367, true, (2117/20000)⟩, ⟨127, false, (81891/250000)⟩, ⟨368, true, (132359/1000000)⟩, ⟨579, true, (108659/1000000)⟩, ⟨169, false, (470613/1000000)⟩, ⟨247, false, (578823/1000000)⟩, ⟨469, true, (262001/1000000)⟩, ⟨167, true, (52487/500000)⟩, ⟨146, true, (192477/500000)⟩, ⟨179, true, (132889/1000000)⟩, ⟨134, false, (865811/1000000)⟩, ⟨123, true, (54879/500000)⟩, ⟨148, true, (398103/1000000)⟩, ⟨89, true, (117617/250000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 32, 34, 36, 37, 39, 40, 43, 44, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 68, 70, 72, 74, 76, 78, 79, 81, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 122, [21, 88, 81, 30, 83, 14, 19], ⟨149, true, (83017/500000)⟩⟩, ⟨.polynomial 29, [35, 89, 97, 30, 98, 19, 77], ⟨457, true, (5883/31250)⟩⟩, ⟨.polynomial 29, [36, 90, 98, 31, 99, 20, 42], ⟨29, true, (249/625)⟩⟩, ⟨.polynomial 101, [64, 91, 98, 21, 99, 31, 79], ⟨157, true, (24837/200000)⟩⟩, ⟨.polynomial 31, [58, 92, 57, 33, 86, 9, 74], ⟨467, true, (95993/500000)⟩⟩, ⟨.polynomial 32, [87, 32, 85, 34, 63, 93, 75], ⟨478, true, (230231/1000000)⟩⟩, ⟨.polynomial 103, [42, 91, 65, 98, 3, 54, 75], ⟨36, true, (30663/200000)⟩⟩, ⟨.polynomial 104, [56, 51, 95, 32, 25, 60, 57], ⟨257, true, (184607/1000000)⟩⟩]
def state50 : List Endpoint := [⟨257, true, (184607/1000000)⟩, ⟨36, true, (30663/200000)⟩, ⟨478, true, (230231/1000000)⟩, ⟨467, true, (95993/500000)⟩, ⟨157, true, (24837/200000)⟩, ⟨29, true, (249/625)⟩, ⟨457, true, (5883/31250)⟩, ⟨149, true, (83017/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 123, [46, 88, 30, 103, 44, 90, 55], ⟨48, true, (447/1600)⟩⟩, ⟨.polynomial 124, [41, 62, 98, 91, 99, 5, 52], ⟨127, true, (174513/1000000)⟩⟩, ⟨.polynomial 125, [100, 90, 10, 92, 32, 63, 57], ⟨468, true, (99311/1000000)⟩⟩, ⟨.polynomial 36, [42, 104, 109, 11, 110, 0, 90], ⟨168, true, (154111/1000000)⟩⟩, ⟨.polynomial 38, [47, 92, 110, 38, 27, 6, 68], ⟨78, true, (188453/1000000)⟩⟩, ⟨.polynomial 106, [36, 68, 100, 101, 70, 21, 85], ⟨379, true, (58311/500000)⟩⟩, ⟨.polynomial 107, [55, 107, 14], ⟨28, true, (99129/250000)⟩⟩, ⟨.polynomial 41, [27, 25, 103], ⟨29, true, (400213/1000000)⟩⟩]
def state51 : List Endpoint := [⟨29, true, (400213/1000000)⟩, ⟨28, true, (99129/250000)⟩, ⟨379, true, (58311/500000)⟩, ⟨78, true, (188453/1000000)⟩, ⟨168, true, (154111/1000000)⟩, ⟨468, true, (99311/1000000)⟩, ⟨127, true, (174513/1000000)⟩, ⟨48, true, (447/1600)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 132, [9, 22, 29], ⟨34, true, (6009/12500)⟩⟩, ⟨.polynomial 43, [28, 27, 3], ⟨39, true, (442863/1000000)⟩⟩, ⟨.polynomial 44, [115, 114, 16], ⟨45, true, (23391/62500)⟩⟩, ⟨.polynomial 45, [116, 29, 27], ⟨49, true, (404261/1000000)⟩⟩, ⟨.polynomial 47, [7, 30, 27], ⟨89, true, (125273/250000)⟩⟩, ⟨.polynomial 48, [111, 110, 25], ⟨245, true, (189967/500000)⟩⟩, ⟨.polynomial 49, [112, 64, 17], ⟨247, true, (417117/1000000)⟩⟩, ⟨.polynomial 133, [15, 13, 19], ⟨125, true, (96661/200000)⟩⟩]
def state52 : List Endpoint := [⟨125, true, (96661/200000)⟩, ⟨247, true, (417117/1000000)⟩, ⟨245, true, (189967/500000)⟩, ⟨89, true, (125273/250000)⟩, ⟨49, true, (404261/1000000)⟩, ⟨45, true, (23391/62500)⟩, ⟨39, true, (442863/1000000)⟩, ⟨34, true, (6009/12500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [113, 24, 27], ⟨258, true, (403467/1000000)⟩⟩, ⟨.polynomial 51, [15, 113, 80], ⟨129, true, (200201/500000)⟩⟩, ⟨.polynomial 53, [26, 31, 28], ⟨289, true, (485393/1000000)⟩⟩, ⟨.polynomial 54, [40, 73, 22], ⟨347, true, (214303/500000)⟩⟩, ⟨.polynomial 55, [41, 113, 80], ⟨349, true, (485771/1000000)⟩⟩, ⟨.polynomial 58, [111, 23, 109], ⟨148, true, (416231/1000000)⟩⟩, ⟨.polynomial 59, [26, 75, 110], ⟨158, true, (95987/200000)⟩⟩, ⟨.polynomial 126, [71, 82], ⟨245, false, (307491/500000)⟩⟩]
def state53 : List Endpoint := [⟨245, false, (307491/500000)⟩, ⟨158, true, (95987/200000)⟩, ⟨148, true, (416231/1000000)⟩, ⟨349, true, (485771/1000000)⟩, ⟨347, true, (214303/500000)⟩, ⟨289, true, (485393/1000000)⟩, ⟨129, true, (200201/500000)⟩, ⟨258, true, (403467/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨245, false, (307491/500000)⟩, ⟨158, true, (95987/200000)⟩, ⟨148, true, (416231/1000000)⟩, ⟨349, true, (485771/1000000)⟩, ⟨347, true, (214303/500000)⟩, ⟨289, true, (485393/1000000)⟩, ⟨129, true, (200201/500000)⟩, ⟨258, true, (403467/1000000)⟩, ⟨125, true, (96661/200000)⟩, ⟨247, true, (417117/1000000)⟩, ⟨245, true, (189967/500000)⟩, ⟨89, true, (125273/250000)⟩, ⟨49, true, (404261/1000000)⟩, ⟨45, true, (23391/62500)⟩, ⟨39, true, (442863/1000000)⟩, ⟨34, true, (6009/12500)⟩, ⟨29, true, (400213/1000000)⟩, ⟨28, true, (99129/250000)⟩, ⟨78, true, (188453/1000000)⟩, ⟨168, true, (154111/1000000)⟩, ⟨468, true, (99311/1000000)⟩, ⟨127, true, (174513/1000000)⟩, ⟨48, true, (447/1600)⟩, ⟨257, true, (184607/1000000)⟩, ⟨36, true, (30663/200000)⟩, ⟨478, true, (230231/1000000)⟩, ⟨157, true, (24837/200000)⟩, ⟨149, true, (83017/500000)⟩, ⟨268, true, (115101/1000000)⟩, ⟨136, true, (1083/6250)⟩, ⟨689, true, (98417/500000)⟩, ⟨568, true, (97683/500000)⟩, ⟨269, true, (86729/500000)⟩, ⟨46, true, (39327/200000)⟩, ⟨479, true, (102929/500000)⟩, ⟨137, true, (159241/1000000)⟩, ⟨79, true, (105403/1000000)⟩, ⟨37, true, (110419/500000)⟩, ⟨27, true, (20181/100000)⟩, ⟨346, true, (13077/100000)⟩, ⟨589, true, (86493/500000)⟩, ⟨569, true, (176397/1000000)⟩, ⟨259, true, (5087/20000)⟩, ⟨489, true, (167371/1000000)⟩, ⟨145, true, (7071/50000)⟩, ⟨234, true, (54883/500000)⟩, ⟨239, true, (150023/1000000)⟩, ⟨378, true, (172393/500000)⟩, ⟨124, true, (698791/1000000)⟩, ⟨56, true, (198771/500000)⟩, ⟨46, false, (81717/200000)⟩, ⟨237, true, (108393/1000000)⟩, ⟨457, false, (267019/1000000)⟩, ⟨26, true, (37683/200000)⟩, ⟨267, true, (132131/1000000)⟩, ⟨456, false, (342723/1000000)⟩, ⟨126, true, (220837/1000000)⟩, ⟨368, true, (132359/1000000)⟩, ⟨579, true, (108659/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 48, 49, 50, 52, 53, 55, 56, 58, 63, 65, 69, 71, 72, 73, 74, 75, 76, 80, 81, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 127, [4, 67], ⟨357, true, (118459/500000)⟩⟩, ⟨.polynomial 66, [46], ⟨123, true, (54883/500000)⟩⟩, ⟨.polynomial 68, [46], ⟨134, false, (42929/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [80, 26, 97, 41, 81, 3], ⟨247, false, (575059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, false⟩, [81, 27, 98, 42, 54, 92, 59], ⟨467, false, (321717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [82, 28, 99, 43, 97, 11, 85], ⟨179, true, (4201/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 34, 97, 59, 19, 16, 89], ⟨456, true, (49441/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 35, 98, 60, 103, 55, 9], ⟨146, true, (197061/500000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (197061/500000)⟩, ⟨456, true, (49441/250000)⟩, ⟨179, true, (4201/31250)⟩, ⟨467, false, (321717/1000000)⟩, ⟨247, false, (575059/1000000)⟩, ⟨134, false, (42929/50000)⟩, ⟨123, true, (54883/500000)⟩, ⟨357, true, (118459/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 36, 99, 61, 103, 17, 33], ⟨467, true, (192339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 37, 100, 62, 102, 30, 88], ⟨167, true, (106447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [85, 96, 46, 48, 23, 20, 92], ⟨457, true, (192809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [86, 97, 47, 49, 60, 98, 52], ⟨567, true, (21613/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 69, 103, 36, 24, 15, 55], ⟨469, true, (1119/4000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 2, 107, 108, 104, 33, 44], ⟨678, true, (109163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [14, 7, 101, 102, 100, 48, 72], ⟨679, true, (56217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [86, 7, 71, 103, 86], ⟨126, false, (96281/250000)⟩⟩]
def state55 : List Endpoint := [⟨126, false, (96281/250000)⟩, ⟨679, true, (56217/500000)⟩, ⟨678, true, (109163/1000000)⟩, ⟨469, true, (1119/4000)⟩, ⟨567, true, (21613/125000)⟩, ⟨457, true, (192809/1000000)⟩, ⟨167, true, (106447/1000000)⟩, ⟨467, true, (192339/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [87, 8, 72, 104, 85, 78], ⟨169, false, (470101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [88, 98, 38, 26, 59, 99, 97], ⟨579, true, (110203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [14, 9, 72, 106, 115, 114, 111], ⟨16, true, (135737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [15, 10, 73, 107, 108, 104, 66], ⟨368, true, (133719/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [89, 14, 106, 41, 89], ⟨127, false, (326021/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [90, 15, 107, 42, 111, 50, 105], ⟨367, true, (106489/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [91, 16, 108, 43, 29, 23, 62], ⟨578, true, (280547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [20, 15, 52, 62, 20], ⟨146, false, (55453/100000)⟩⟩]
def state56 : List Endpoint := [⟨146, false, (55453/100000)⟩, ⟨578, true, (280547/1000000)⟩, ⟨367, true, (106489/1000000)⟩, ⟨127, false, (326021/1000000)⟩, ⟨368, true, (133719/1000000)⟩, ⟨16, true, (135737/1000000)⟩, ⟨579, true, (110203/1000000)⟩, ⟨169, false, (470101/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [21, 16, 53, 63, 109, 26], ⟨468, true, (53043/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [22, 106, 60, 29, 22], ⟨347, false, (606339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 17, 4, 65, 24, 74, 47], ⟨126, true, (113589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 18, 5, 66, 94, 79], ⟨456, false, (336083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [94, 15, 112, 67, 79, 37, 114], ⟨267, true, (6771/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [92, 59, 113, 9, 127, 46, 45], ⟨26, true, (24557/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [6, 20, 21, 111, 89, 2], ⟨457, false, (52227/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [92, 110, 8, 57, 80, 12, 122], ⟨67, true, (144697/1000000)⟩⟩]
def state57 : List Endpoint := [⟨67, true, (144697/1000000)⟩, ⟨457, false, (52227/200000)⟩, ⟨26, true, (24557/125000)⟩, ⟨267, true, (6771/50000)⟩, ⟨456, false, (336083/1000000)⟩, ⟨126, true, (113589/500000)⟩, ⟨347, false, (606339/1000000)⟩, ⟨468, true, (53043/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨67, true, (144697/1000000)⟩, ⟨457, false, (52227/200000)⟩, ⟨26, true, (24557/125000)⟩, ⟨267, true, (6771/50000)⟩, ⟨456, false, (336083/1000000)⟩, ⟨126, true, (113589/500000)⟩, ⟨468, true, (53043/500000)⟩, ⟨578, true, (280547/1000000)⟩, ⟨367, true, (106489/1000000)⟩, ⟨127, false, (326021/1000000)⟩, ⟨368, true, (133719/1000000)⟩, ⟨16, true, (135737/1000000)⟩, ⟨579, true, (110203/1000000)⟩, ⟨169, false, (470101/1000000)⟩, ⟨126, false, (96281/250000)⟩, ⟨679, true, (56217/500000)⟩, ⟨678, true, (109163/1000000)⟩, ⟨469, true, (1119/4000)⟩, ⟨567, true, (21613/125000)⟩, ⟨457, true, (192809/1000000)⟩, ⟨167, true, (106447/1000000)⟩, ⟨467, true, (192339/1000000)⟩, ⟨146, true, (197061/500000)⟩, ⟨456, true, (49441/250000)⟩, ⟨179, true, (4201/31250)⟩, ⟨467, false, (321717/1000000)⟩, ⟨247, false, (575059/1000000)⟩, ⟨134, false, (42929/50000)⟩, ⟨123, true, (54883/500000)⟩, ⟨357, true, (118459/500000)⟩, ⟨148, true, (416231/1000000)⟩, ⟨289, true, (485393/1000000)⟩, ⟨125, true, (96661/200000)⟩, ⟨89, true, (125273/250000)⟩, ⟨39, true, (442863/1000000)⟩, ⟨34, true, (6009/12500)⟩, ⟨78, true, (188453/1000000)⟩, ⟨168, true, (154111/1000000)⟩, ⟨127, true, (174513/1000000)⟩, ⟨48, true, (447/1600)⟩, ⟨257, true, (184607/1000000)⟩, ⟨36, true, (30663/200000)⟩, ⟨157, true, (24837/200000)⟩, ⟨149, true, (83017/500000)⟩, ⟨268, true, (115101/1000000)⟩, ⟨136, true, (1083/6250)⟩, ⟨269, true, (86729/500000)⟩, ⟨46, true, (39327/200000)⟩, ⟨479, true, (102929/500000)⟩, ⟨79, true, (105403/1000000)⟩, ⟨37, true, (110419/500000)⟩, ⟨346, true, (13077/100000)⟩, ⟨234, true, (54883/500000)⟩, ⟨239, true, (150023/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 37, 40, 43, 46, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 64, 65, 66, 68, 69, 71, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [13, 15, 24, 20, 28, 84, 53], ⟨237, true, (109921/1000000)⟩⟩, ⟨.polynomial 113, [3, 48, 83], ⟨24, true, (486091/1000000)⟩⟩, ⟨.polynomial 113, [74, 4, 84], ⟨46, false, (12517/31250)⟩⟩, ⟨.polynomial 70, [5, 88, 47], ⟨28, true, (404557/1000000)⟩⟩, ⟨.polynomial 134, [54, 92, 33], ⟨35, true, (137689/250000)⟩⟩, ⟨.polynomial 0, [72, 90, 15], ⟨36, false, (157891/500000)⟩⟩, ⟨.polynomial 73, [95, 94, 25], ⟨45, true, (378809/1000000)⟩⟩, ⟨.polynomial 74, [95, 7, 25], ⟨56, true, (410601/1000000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (410601/1000000)⟩, ⟨45, true, (378809/1000000)⟩, ⟨36, false, (157891/500000)⟩, ⟨35, true, (137689/250000)⟩, ⟨28, true, (404557/1000000)⟩, ⟨46, false, (12517/31250)⟩, ⟨24, true, (486091/1000000)⟩, ⟨237, true, (109921/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 75, [96, 44, 15], ⟨58, true, (281/500)⟩⟩, ⟨.polynomial 76, [9, 58, 24], ⟨69, true, (181267/500000)⟩⟩, ⟨.polynomial 78, [92, 91, 33], ⟨245, true, (95941/250000)⟩⟩, ⟨.polynomial 79, [93, 16, 33], ⟨124, true, (7143/10000)⟩⟩, ⟨.polynomial 80, [94, 15, 33], ⟨247, true, (420759/1000000)⟩⟩, ⟨.polynomial 81, [95, 59, 30], ⟨249, true, (17069/31250)⟩⟩, ⟨.polynomial 1, [52, 94, 38], ⟨129, true, (80389/200000)⟩⟩, ⟨.polynomial 82, [18, 59, 31], ⟨278, true, (89921/250000)⟩⟩]
def state59 : List Endpoint := [⟨278, true, (89921/250000)⟩, ⟨129, true, (80389/200000)⟩, ⟨249, true, (17069/31250)⟩, ⟨247, true, (420759/1000000)⟩, ⟨124, true, (7143/10000)⟩, ⟨245, true, (95941/250000)⟩, ⟨69, true, (181267/500000)⟩, ⟨58, true, (281/500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 135, [67, 61, 38], ⟨134, true, (174543/250000)⟩⟩, ⟨.polynomial 116, [68, 25, 38], ⟨347, true, (214799/500000)⟩⟩, ⟨.polynomial 84, [63, 28, 55], ⟨138, true, (46111/100000)⟩⟩, ⟨.polynomial 85, [27, 29, 35], ⟨378, true, (349371/1000000)⟩⟩, ⟨.polynomial 87, [62, 38, 40], ⟨156, true, (25221/62500)⟩⟩, ⟨.polynomial 88, [63, 28, 94], ⟨158, true, (124433/250000)⟩⟩, ⟨.polynomial 4, [114, 10, 113, 74, 94], ⟨123, true, (111069/1000000)⟩⟩, ⟨.polynomial 8, [115, 101, 57, 107, 17], ⟨239, true, (31563/200000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (31563/200000)⟩, ⟨123, true, (111069/1000000)⟩, ⟨158, true, (124433/250000)⟩, ⟨156, true, (25221/62500)⟩, ⟨378, true, (349371/1000000)⟩, ⟨138, true, (46111/100000)⟩, ⟨347, true, (214799/500000)⟩, ⟨134, true, (174543/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 9, [1, 103, 107, 7, 83], ⟨234, true, (22103/200000)⟩⟩, ⟨.polynomial 12, [0, 55, 13, 104, 52], ⟨248, true, (32737/250000)⟩⟩, ⟨.polynomial 117, [15, 69, 14, 102, 91], ⟨145, true, (150161/1000000)⟩⟩, ⟨.polynomial 92, [104, 70, 103, 57, 81], ⟨489, true, (88481/500000)⟩⟩, ⟨.polynomial 128, [99, 29, 116, 17, 21], ⟨257, false, (381441/1000000)⟩⟩, ⟨.polynomial 93, [22, 103, 84, 105, 83], ⟨59, true, (74047/500000)⟩⟩, ⟨.polynomial 13, [19, 104, 62, 106, 84], ⟨259, true, (1647/6250)⟩⟩, ⟨.polynomial 118, [54, 105, 107, 10, 85], ⟨569, true, (45687/250000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (45687/250000)⟩, ⟨259, true, (1647/6250)⟩, ⟨59, true, (74047/500000)⟩, ⟨257, false, (381441/1000000)⟩, ⟨489, true, (88481/500000)⟩, ⟨145, true, (150161/1000000)⟩, ⟨248, true, (32737/250000)⟩, ⟨234, true, (22103/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 94, [109, 106, 108, 10, 86], ⟨589, true, (11221/62500)⟩⟩, ⟨.polynomial 15, [124, 16, 123, 10, 99], ⟨13, true, (54983/500000)⟩⟩, ⟨.polynomial 119, [118, 56, 116, 79, 48], ⟨346, true, (17127/125000)⟩⟩, ⟨.polynomial 120, [124, 75, 123, 22, 36], ⟨27, true, (215593/1000000)⟩⟩, ⟨.polynomial 121, [125, 65, 124, 18, 37], ⟨37, true, (237371/1000000)⟩⟩, ⟨.polynomial 130, [126, 49, 125, 85, 38], ⟨79, true, (112561/1000000)⟩⟩, ⟨.polynomial 136, [25, 58, 41, 113, 63], ⟨127, true, (178363/1000000)⟩⟩, ⟨.polynomial 131, [21, 59, 47, 114, 64], ⟨137, true, (43231/250000)⟩⟩]
def state62 : List Endpoint := [⟨137, true, (43231/250000)⟩, ⟨127, true, (178363/1000000)⟩, ⟨79, true, (112561/1000000)⟩, ⟨37, true, (237371/1000000)⟩, ⟨27, true, (215593/1000000)⟩, ⟨346, true, (17127/125000)⟩, ⟨13, true, (54983/500000)⟩, ⟨589, true, (11221/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨137, true, (43231/250000)⟩, ⟨127, true, (178363/1000000)⟩, ⟨79, true, (112561/1000000)⟩, ⟨37, true, (237371/1000000)⟩, ⟨27, true, (215593/1000000)⟩, ⟨346, true, (17127/125000)⟩, ⟨13, true, (54983/500000)⟩, ⟨589, true, (11221/62500)⟩, ⟨569, true, (45687/250000)⟩, ⟨259, true, (1647/6250)⟩, ⟨59, true, (74047/500000)⟩, ⟨257, false, (381441/1000000)⟩, ⟨489, true, (88481/500000)⟩, ⟨145, true, (150161/1000000)⟩, ⟨248, true, (32737/250000)⟩, ⟨234, true, (22103/200000)⟩, ⟨239, true, (31563/200000)⟩, ⟨123, true, (111069/1000000)⟩, ⟨156, true, (25221/62500)⟩, ⟨378, true, (349371/1000000)⟩, ⟨138, true, (46111/100000)⟩, ⟨134, true, (174543/250000)⟩, ⟨278, true, (89921/250000)⟩, ⟨129, true, (80389/200000)⟩, ⟨249, true, (17069/31250)⟩, ⟨247, true, (420759/1000000)⟩, ⟨124, true, (7143/10000)⟩, ⟨245, true, (95941/250000)⟩, ⟨69, true, (181267/500000)⟩, ⟨58, true, (281/500)⟩, ⟨56, true, (410601/1000000)⟩, ⟨45, true, (378809/1000000)⟩, ⟨35, true, (137689/250000)⟩, ⟨28, true, (404557/1000000)⟩, ⟨46, false, (12517/31250)⟩, ⟨24, true, (486091/1000000)⟩, ⟨237, true, (109921/1000000)⟩, ⟨67, true, (144697/1000000)⟩, ⟨457, false, (52227/200000)⟩, ⟨26, true, (24557/125000)⟩, ⟨267, true, (6771/50000)⟩, ⟨456, false, (336083/1000000)⟩, ⟨126, true, (113589/500000)⟩, ⟨468, true, (53043/500000)⟩, ⟨578, true, (280547/1000000)⟩, ⟨367, true, (106489/1000000)⟩, ⟨127, false, (326021/1000000)⟩, ⟨368, true, (133719/1000000)⟩, ⟨16, true, (135737/1000000)⟩, ⟨579, true, (110203/1000000)⟩, ⟨169, false, (470101/1000000)⟩, ⟨469, true, (1119/4000)⟩, ⟨167, true, (106447/1000000)⟩, ⟨146, true, (197061/500000)⟩, ⟨179, true, (4201/31250)⟩, ⟨247, false, (575059/1000000)⟩, ⟨134, false, (42929/50000)⟩, ⟨148, true, (416231/1000000)⟩, ⟨289, true, (485393/1000000)⟩, ⟨89, true, (125273/250000)⟩, ⟨34, true, (6009/12500)⟩, ⟨78, true, (188453/1000000)⟩, ⟨48, true, (447/1600)⟩, ⟨36, true, (30663/200000)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 57, 60, 62, 64, 66, 67, 70, 71, 73, 75, 76, 79, 81, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 137, [36, 10, 88, 32, 16, 96, 79], ⟨379, true, (23819/200000)⟩⟩, ⟨.polynomial 96, [26, 11, 89, 32, 25, 97, 80], ⟨479, true, (214983/1000000)⟩⟩, ⟨.polynomial 20, [24, 12, 60, 98, 90, 31, 81], ⟨789, true, (3412/15625)⟩⟩, ⟨.polynomial 21, [24, 96, 60, 66, 90, 51, 71], ⟨46, true, (207593/1000000)⟩⟩, ⟨.polynomial 22, [96, 63, 90, 37, 20, 97, 79], ⟨269, true, (182307/1000000)⟩⟩, ⟨.polynomial 23, [32, 98, 94, 67, 95, 34, 83], ⟨456, true, (101059/500000)⟩⟩, ⟨.polynomial 25, [36, 20, 99, 33, 35, 96, 86], ⟨568, true, (51349/250000)⟩⟩, ⟨.polynomial 138, [44, 21, 68, 97, 100, 32, 87], ⟨678, true, (109571/1000000)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (109571/1000000)⟩, ⟨568, true, (51349/250000)⟩, ⟨456, true, (101059/500000)⟩, ⟨269, true, (182307/1000000)⟩, ⟨46, true, (207593/1000000)⟩, ⟨789, true, (3412/15625)⟩, ⟨479, true, (214983/1000000)⟩, ⟨379, true, (23819/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 27, [101, 32, 67, 98, 36, 22, 88], ⟨689, true, (209959/1000000)⟩⟩, ⟨.polynomial 99, [61, 24, 54, 35, 9, 99, 64], ⟨136, true, (22587/125000)⟩⟩, ⟨.polynomial 100, [67, 102, 30, 100, 97, 52, 66], ⟨268, true, (119639/1000000)⟩⟩, ⟨.polynomial 122, [24, 99, 93, 36, 95, 12, 22], ⟨149, true, (45671/250000)⟩⟩, ⟨.polynomial 29, [43, 100, 108, 36, 109, 21, 89], ⟨457, true, (195607/1000000)⟩⟩, ⟨.polynomial 29, [44, 101, 109, 37, 110, 22, 51], ⟨29, true, (211641/500000)⟩⟩, ⟨.polynomial 101, [78, 102, 109, 23, 110, 37, 91], ⟨157, true, (31843/250000)⟩⟩, ⟨.polynomial 31, [68, 103, 67, 39, 98, 10, 88], ⟨467, true, (100957/500000)⟩⟩]
def state64 : List Endpoint := [⟨467, true, (100957/500000)⟩, ⟨157, true, (31843/250000)⟩, ⟨29, true, (211641/500000)⟩, ⟨457, true, (195607/1000000)⟩, ⟨149, true, (45671/250000)⟩, ⟨268, true, (119639/1000000)⟩, ⟨136, true, (22587/125000)⟩, ⟨689, true, (209959/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 32, [99, 74, 97, 40, 73, 104, 89], ⟨478, true, (243287/1000000)⟩⟩, ⟨.polynomial 103, [50, 103, 76, 109, 3, 64, 89], ⟨36, true, (81241/500000)⟩⟩, ⟨.polynomial 104, [67, 60, 106, 36, 27, 70, 68], ⟨257, true, (192757/1000000)⟩⟩, ⟨.polynomial 123, [54, 100, 33, 114, 52, 102, 65], ⟨48, true, (145709/500000)⟩⟩, ⟨.polynomial 124, [47, 72, 109, 103, 110, 5, 61], ⟨127, true, (182529/1000000)⟩⟩, ⟨.polynomial 36, [47, 114, 119, 10, 120, 64, 101], ⟨168, true, (158949/1000000)⟩⟩, ⟨.polynomial 38, [82, 103, 120, 41, 28, 5, 78], ⟨78, true, (4919/25000)⟩⟩, ⟨.polynomial 107, [62, 116, 12], ⟨28, true, (81819/200000)⟩⟩]
def state65 : List Endpoint := [⟨28, true, (81819/200000)⟩, ⟨78, true, (4919/25000)⟩, ⟨168, true, (158949/1000000)⟩, ⟨127, true, (182529/1000000)⟩, ⟨48, true, (145709/500000)⟩, ⟨257, true, (192757/1000000)⟩, ⟨36, true, (81241/500000)⟩, ⟨478, true, (243287/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨28, true, (81819/200000)⟩, ⟨78, true, (4919/25000)⟩, ⟨168, true, (158949/1000000)⟩, ⟨127, true, (182529/1000000)⟩, ⟨48, true, (145709/500000)⟩, ⟨257, true, (192757/1000000)⟩, ⟨36, true, (81241/500000)⟩, ⟨478, true, (243287/1000000)⟩, ⟨467, true, (100957/500000)⟩, ⟨157, true, (31843/250000)⟩, ⟨29, true, (211641/500000)⟩, ⟨457, true, (195607/1000000)⟩, ⟨149, true, (45671/250000)⟩, ⟨268, true, (119639/1000000)⟩, ⟨136, true, (22587/125000)⟩, ⟨689, true, (209959/1000000)⟩, ⟨678, true, (109571/1000000)⟩, ⟨568, true, (51349/250000)⟩, ⟨456, true, (101059/500000)⟩, ⟨269, true, (182307/1000000)⟩, ⟨46, true, (207593/1000000)⟩, ⟨789, true, (3412/15625)⟩, ⟨479, true, (214983/1000000)⟩, ⟨379, true, (23819/200000)⟩, ⟨137, true, (43231/250000)⟩, ⟨79, true, (112561/1000000)⟩, ⟨37, true, (237371/1000000)⟩, ⟨27, true, (215593/1000000)⟩, ⟨346, true, (17127/125000)⟩, ⟨589, true, (11221/62500)⟩, ⟨569, true, (45687/250000)⟩, ⟨259, true, (1647/6250)⟩, ⟨489, true, (88481/500000)⟩, ⟨234, true, (22103/200000)⟩, ⟨239, true, (31563/200000)⟩, ⟨123, true, (111069/1000000)⟩, ⟨124, true, (7143/10000)⟩, ⟨56, true, (410601/1000000)⟩, ⟨46, false, (12517/31250)⟩, ⟨237, true, (109921/1000000)⟩, ⟨457, false, (52227/200000)⟩, ⟨26, true, (24557/125000)⟩, ⟨267, true, (6771/50000)⟩, ⟨456, false, (336083/1000000)⟩, ⟨126, true, (113589/500000)⟩, ⟨578, true, (280547/1000000)⟩, ⟨367, true, (106489/1000000)⟩, ⟨368, true, (133719/1000000)⟩, ⟨579, true, (110203/1000000)⟩, ⟨469, true, (1119/4000)⟩, ⟨167, true, (106447/1000000)⟩, ⟨146, true, (197061/500000)⟩, ⟨179, true, (4201/31250)⟩, ⟨247, false, (575059/1000000)⟩, ⟨134, false, (42929/50000)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨35, false, (866393/1000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 36, 39, 40, 41, 50, 54, 58, 60, 62, 63, 64, 65, 66, 68, 69, 71, 73, 75, 76, 77, 78, 79, 80, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 43, [26, 25, 23], ⟨39, true, (469027/1000000)⟩⟩, ⟨.polynomial 44, [88, 87, 12], ⟨45, true, (381607/1000000)⟩⟩, ⟨.polynomial 45, [89, 27, 24], ⟨49, true, (6571/15625)⟩⟩, ⟨.polynomial 47, [4, 28, 24], ⟨89, true, (527689/1000000)⟩⟩, ⟨.polynomial 48, [84, 83, 22], ⟨245, true, (194059/500000)⟩⟩, ⟨.polynomial 49, [85, 47, 13], ⟨247, true, (215167/500000)⟩⟩, ⟨.polynomial 50, [85, 19, 23], ⟨258, true, (83607/200000)⟩⟩, ⟨.polynomial 51, [10, 85, 59], ⟨129, true, (409961/1000000)⟩⟩]
def state66 : List Endpoint := [⟨129, true, (409961/1000000)⟩, ⟨258, true, (83607/200000)⟩, ⟨247, true, (215167/500000)⟩, ⟨245, true, (194059/500000)⟩, ⟨89, true, (527689/1000000)⟩, ⟨49, true, (6571/15625)⟩, ⟨45, true, (381607/1000000)⟩, ⟨39, true, (469027/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 53, [21, 27, 23], ⟨289, true, (102381/200000)⟩⟩, ⟨.polynomial 139, [37, 23, 60], ⟨134, true, (355917/500000)⟩⟩, ⟨.polynomial 139, [64, 38, 24], ⟨146, false, (135217/250000)⟩⟩, ⟨.polynomial 54, [39, 57, 19], ⟨347, true, (445419/1000000)⟩⟩, ⟨.polynomial 55, [40, 88, 61], ⟨349, true, (254883/500000)⟩⟩, ⟨.polynomial 140, [59, 60, 29], ⟨378, true, (349779/1000000)⟩⟩, ⟨.polynomial 141, [3, 22, 64], ⟨147, false, (232507/1000000)⟩⟩, ⟨.polynomial 58, [88, 22, 86], ⟨148, true, (429287/1000000)⟩⟩]
def state67 : List Endpoint := [⟨148, true, (429287/1000000)⟩, ⟨147, false, (232507/1000000)⟩, ⟨378, true, (349779/1000000)⟩, ⟨349, true, (254883/500000)⟩, ⟨347, true, (445419/1000000)⟩, ⟨146, false, (135217/250000)⟩, ⟨134, true, (355917/500000)⟩, ⟨289, true, (102381/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 59, [25, 61, 87], ⟨158, true, (500919/1000000)⟩⟩, ⟨.polynomial 126, [57, 70], ⟨245, false, (74547/125000)⟩⟩, ⟨.polynomial 127, [6, 80], ⟨357, true, (246211/1000000)⟩⟩, ⟨.polynomial 142, [30, 4], ⟨145, true, (151149/1000000)⟩⟩, ⟨.polynomial 68, [0], ⟨134, false, (848851/1000000)⟩⟩, ⟨.polynomial 68, [11], ⟨145, false, (144083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [91, 27, 108, 49, 92, 4], ⟨247, false, (567747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, false⟩, [92, 28, 109, 50, 61, 103, 66], ⟨467, false, (156941/500000)⟩⟩]
def state68 : List Endpoint := [⟨467, false, (156941/500000)⟩, ⟨247, false, (567747/1000000)⟩, ⟨145, false, (144083/500000)⟩, ⟨134, false, (848851/1000000)⟩, ⟨145, true, (151149/1000000)⟩, ⟨357, true, (246211/1000000)⟩, ⟨245, false, (74547/125000)⟩, ⟨158, true, (500919/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [93, 29, 110, 51, 108, 16, 96], ⟨179, true, (3393/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 38, 108, 66, 23, 20, 100], ⟨456, true, (101469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 39, 109, 67, 114, 62, 10], ⟨146, true, (403189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 40, 110, 68, 112, 30, 98], ⟨167, true, (10777/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [95, 106, 53, 55, 26, 23, 102], ⟨457, true, (49821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [96, 107, 54, 56, 66, 108, 59], ⟨567, true, (179511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [96, 11, 116, 56, 95, 90], ⟨378, false, (92207/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [96, 78, 114, 37, 28, 18, 63], ⟨469, true, (294053/1000000)⟩⟩]
def state69 : List Endpoint := [⟨469, true, (294053/1000000)⟩, ⟨378, false, (92207/200000)⟩, ⟨567, true, (179511/1000000)⟩, ⟨457, true, (49821/250000)⟩, ⟨167, true, (10777/100000)⟩, ⟨146, true, (403189/1000000)⟩, ⟨456, true, (101469/500000)⟩, ⟨179, true, (3393/25000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨469, true, (294053/1000000)⟩, ⟨378, false, (92207/200000)⟩, ⟨567, true, (179511/1000000)⟩, ⟨457, true, (49821/250000)⟩, ⟨167, true, (10777/100000)⟩, ⟨146, true, (403189/1000000)⟩, ⟨456, true, (101469/500000)⟩, ⟨179, true, (3393/25000)⟩, ⟨467, false, (156941/500000)⟩, ⟨247, false, (567747/1000000)⟩, ⟨145, false, (144083/500000)⟩, ⟨134, false, (848851/1000000)⟩, ⟨357, true, (246211/1000000)⟩, ⟨245, false, (74547/125000)⟩, ⟨158, true, (500919/1000000)⟩, ⟨148, true, (429287/1000000)⟩, ⟨378, true, (349779/1000000)⟩, ⟨347, true, (445419/1000000)⟩, ⟨289, true, (102381/200000)⟩, ⟨258, true, (83607/200000)⟩, ⟨247, true, (215167/500000)⟩, ⟨89, true, (527689/1000000)⟩, ⟨49, true, (6571/15625)⟩, ⟨39, true, (469027/1000000)⟩, ⟨28, true, (81819/200000)⟩, ⟨78, true, (4919/25000)⟩, ⟨168, true, (158949/1000000)⟩, ⟨127, true, (182529/1000000)⟩, ⟨48, true, (145709/500000)⟩, ⟨257, true, (192757/1000000)⟩, ⟨467, true, (100957/500000)⟩, ⟨157, true, (31843/250000)⟩, ⟨29, true, (211641/500000)⟩, ⟨149, true, (45671/250000)⟩, ⟨268, true, (119639/1000000)⟩, ⟨136, true, (22587/125000)⟩, ⟨689, true, (209959/1000000)⟩, ⟨269, true, (182307/1000000)⟩, ⟨46, true, (207593/1000000)⟩, ⟨479, true, (214983/1000000)⟩, ⟨137, true, (43231/250000)⟩, ⟨37, true, (237371/1000000)⟩, ⟨346, true, (17127/125000)⟩, ⟨589, true, (11221/62500)⟩, ⟨259, true, (1647/6250)⟩, ⟨234, true, (22103/200000)⟩, ⟨239, true, (31563/200000)⟩, ⟨123, true, (111069/1000000)⟩, ⟨124, true, (7143/10000)⟩, ⟨56, true, (410601/1000000)⟩, ⟨237, true, (109921/1000000)⟩, ⟨457, false, (52227/200000)⟩, ⟨267, true, (6771/50000)⟩, ⟨126, true, (113589/500000)⟩, ⟨579, true, (110203/1000000)⟩, ⟨15, true, (10847/100000)⟩, ⟨158, false, (155954428527/200000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨345, false, (45752176257/100000000000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 44, 45, 46, 47, 51, 52, 54, 56, 58, 60, 61, 63, 65, 66, 67, 68, 69, 71, 72, 74, 76, 80, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [13, 6, 77, 78, 76, 39, 54], ⟨679, true, (7169/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [64, 6, 54, 79, 64], ⟨126, false, (376057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 7, 55, 80, 64, 59], ⟨169, false, (234701/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 74, 30, 23, 47, 75, 73], ⟨579, true, (111181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [13, 34, 56, 82, 91, 90, 87], ⟨16, true, (27473/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [14, 35, 57, 83, 84, 80, 21], ⟨368, true, (135061/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [68, 13, 82, 33, 86, 41, 80], ⟨367, true, (13467/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [69, 14, 83, 34, 26, 21, 50], ⟨578, true, (11681/40000)⟩⟩]
def state70 : List Endpoint := [⟨578, true, (11681/40000)⟩, ⟨367, true, (13467/125000)⟩, ⟨368, true, (135061/1000000)⟩, ⟨16, true, (27473/200000)⟩, ⟨579, true, (111181/1000000)⟩, ⟨169, false, (234701/500000)⟩, ⟨126, false, (376057/1000000)⟩, ⟨679, true, (7169/62500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 13, 43, 50, 19], ⟨346, false, (132483/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [20, 14, 44, 51, 20], ⟨146, false, (531139/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [21, 15, 45, 52, 85, 25], ⟨468, true, (56733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [22, 82, 51, 28, 22], ⟨347, false, (582927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 42, 5, 54, 59, 60, 39], ⟨126, true, (119677/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 43, 6, 55, 74, 64], ⟨456, false, (326803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [74, 14, 88, 56, 64, 34, 90], ⟨267, true, (68879/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [73, 51, 89, 9, 103, 39, 47], ⟨26, true, (203469/1000000)⟩⟩]
def state71 : List Endpoint := [⟨26, true, (203469/1000000)⟩, ⟨267, true, (68879/500000)⟩, ⟨456, false, (326803/1000000)⟩, ⟨126, true, (119677/500000)⟩, ⟨347, false, (582927/1000000)⟩, ⟨468, true, (56733/500000)⟩, ⟨146, false, (531139/1000000)⟩, ⟨346, false, (132483/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 20, 46, 87, 64, 3], ⟨127, true, (186843/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [7, 21, 47, 88, 28, 8], ⟨347, false, (574381/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [8, 22, 48, 89, 28, 4], ⟨457, false, (122903/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [75, 88, 11, 50, 68, 14, 100], ⟨67, true, (147493/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [17, 19, 27, 24, 67, 100, 66], ⟨237, true, (14037/125000)⟩⟩, ⟨.polynomial 113, [5, 59, 99], ⟨24, true, (252031/500000)⟩⟩, ⟨.polynomial 70, [6, 103, 56], ⟨28, true, (104027/250000)⟩⟩, ⟨.polynomial 134, [64, 107, 35], ⟨35, true, (288291/500000)⟩⟩]
def state72 : List Endpoint := [⟨35, true, (288291/500000)⟩, ⟨28, true, (104027/250000)⟩, ⟨24, true, (252031/500000)⟩, ⟨237, true, (14037/125000)⟩, ⟨67, true, (147493/1000000)⟩, ⟨457, false, (122903/500000)⟩, ⟨347, false, (574381/1000000)⟩, ⟨127, true, (186843/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨35, true, (288291/500000)⟩, ⟨28, true, (104027/250000)⟩, ⟨24, true, (252031/500000)⟩, ⟨237, true, (14037/125000)⟩, ⟨67, true, (147493/1000000)⟩, ⟨457, false, (122903/500000)⟩, ⟨347, false, (574381/1000000)⟩, ⟨127, true, (186843/1000000)⟩, ⟨26, true, (203469/1000000)⟩, ⟨267, true, (68879/500000)⟩, ⟨456, false, (326803/1000000)⟩, ⟨126, true, (119677/500000)⟩, ⟨468, true, (56733/500000)⟩, ⟨578, true, (11681/40000)⟩, ⟨367, true, (13467/125000)⟩, ⟨368, true, (135061/1000000)⟩, ⟨16, true, (27473/200000)⟩, ⟨579, true, (111181/1000000)⟩, ⟨169, false, (234701/500000)⟩, ⟨126, false, (376057/1000000)⟩, ⟨679, true, (7169/62500)⟩, ⟨469, true, (294053/1000000)⟩, ⟨378, false, (92207/200000)⟩, ⟨567, true, (179511/1000000)⟩, ⟨457, true, (49821/250000)⟩, ⟨167, true, (10777/100000)⟩, ⟨146, true, (403189/1000000)⟩, ⟨456, true, (101469/500000)⟩, ⟨179, true, (3393/25000)⟩, ⟨467, false, (156941/500000)⟩, ⟨247, false, (567747/1000000)⟩, ⟨145, false, (144083/500000)⟩, ⟨134, false, (848851/1000000)⟩, ⟨357, true, (246211/1000000)⟩, ⟨148, true, (429287/1000000)⟩, ⟨289, true, (102381/200000)⟩, ⟨89, true, (527689/1000000)⟩, ⟨49, true, (6571/15625)⟩, ⟨39, true, (469027/1000000)⟩, ⟨78, true, (4919/25000)⟩, ⟨168, true, (158949/1000000)⟩, ⟨48, true, (145709/500000)⟩, ⟨257, true, (192757/1000000)⟩, ⟨467, true, (100957/500000)⟩, ⟨157, true, (31843/250000)⟩, ⟨149, true, (45671/250000)⟩, ⟨136, true, (22587/125000)⟩, ⟨269, true, (182307/1000000)⟩, ⟨479, true, (214983/1000000)⟩, ⟨346, true, (17127/125000)⟩, ⟨234, true, (22103/200000)⟩, ⟨15, true, (10847/100000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 42, 45, 46, 47, 49, 50, 52, 53, 54, 55, 57, 59, 61, 63, 66, 69, 79, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 0, [55, 72, 15], ⟨36, false, (7861/25000)⟩⟩, ⟨.polynomial 73, [77, 76, 25], ⟨45, true, (96321/250000)⟩⟩, ⟨.polynomial 74, [77, 6, 25], ⟨56, true, (105001/250000)⟩⟩, ⟨.polynomial 75, [78, 42, 16], ⟨58, true, (116357/200000)⟩⟩, ⟨.polynomial 78, [73, 72, 31], ⟨245, true, (194469/500000)⟩⟩, ⟨.polynomial 79, [74, 16, 31], ⟨124, true, (735543/1000000)⟩⟩, ⟨.polynomial 80, [75, 15, 49], ⟨247, true, (13521/31250)⟩⟩, ⟨.polynomial 81, [76, 54, 28], ⟨249, true, (7117/12500)⟩⟩]
def state73 : List Endpoint := [⟨249, true, (7117/12500)⟩, ⟨247, true, (13521/31250)⟩, ⟨124, true, (735543/1000000)⟩, ⟨245, true, (194469/500000)⟩, ⟨58, true, (116357/200000)⟩, ⟨56, true, (105001/250000)⟩, ⟨45, true, (96321/250000)⟩, ⟨36, false, (7861/25000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 115, [50, 15, 52], ⟨125, true, (126743/250000)⟩⟩, ⟨.polynomial 1, [16, 76, 37], ⟨129, true, (415563/1000000)⟩⟩, ⟨.polynomial 135, [59, 56, 36], ⟨134, true, (720901/1000000)⟩⟩, ⟨.polynomial 116, [60, 25, 54], ⟨347, true, (223333/500000)⟩⟩, ⟨.polynomial 84, [58, 27, 52], ⟨138, true, (237353/500000)⟩⟩, ⟨.polynomial 87, [57, 36, 38], ⟨156, true, (414653/1000000)⟩⟩, ⟨.polynomial 89, [39, 42, 34], ⟨169, true, (179097/500000)⟩⟩, ⟨.polynomial 4, [94, 9, 93, 65, 74], ⟨123, true, (114033/1000000)⟩⟩]
def state74 : List Endpoint := [⟨123, true, (114033/1000000)⟩, ⟨169, true, (179097/500000)⟩, ⟨156, true, (414653/1000000)⟩, ⟨138, true, (237353/500000)⟩, ⟨347, true, (223333/500000)⟩, ⟨134, true, (720901/1000000)⟩, ⟨129, true, (415563/1000000)⟩, ⟨125, true, (126743/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 8, [95, 81, 54, 87, 15], ⟨239, true, (166227/1000000)⟩⟩, ⟨.polynomial 9, [1, 83, 87, 6, 69], ⟨234, true, (14253/125000)⟩⟩, ⟨.polynomial 92, [82, 63, 81, 52, 49], ⟨489, true, (197501/1000000)⟩⟩, ⟨.polynomial 93, [17, 80, 70, 82, 50], ⟨59, true, (159349/1000000)⟩⟩, ⟨.polynomial 13, [15, 81, 11, 83, 51], ⟨259, true, (289137/1000000)⟩⟩, ⟨.polynomial 118, [48, 82, 84, 7, 52], ⟨569, true, (39863/200000)⟩⟩, ⟨.polynomial 143, [38, 83, 95, 8, 40], ⟨15, true, (13671/125000)⟩⟩, ⟨.polynomial 119, [94, 49, 92, 69, 42], ⟨346, true, (36099/250000)⟩⟩]
def state75 : List Endpoint := [⟨346, true, (36099/250000)⟩, ⟨15, true, (13671/125000)⟩, ⟨569, true, (39863/200000)⟩, ⟨259, true, (289137/1000000)⟩, ⟨59, true, (159349/1000000)⟩, ⟨489, true, (197501/1000000)⟩, ⟨234, true, (14253/125000)⟩, ⟨239, true, (166227/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 120, [100, 66, 99, 17, 29], ⟨27, true, (236629/1000000)⟩⟩, ⟨.polynomial 121, [101, 58, 100, 13, 30], ⟨37, true, (65537/250000)⟩⟩, ⟨.polynomial 130, [102, 43, 101, 74, 31], ⟨79, true, (123403/1000000)⟩⟩, ⟨.polynomial 131, [15, 52, 41, 89, 56], ⟨137, true, (185281/1000000)⟩⟩, ⟨.polynomial 96, [21, 8, 95, 26, 20, 103, 86], ⟨479, true, (22859/100000)⟩⟩, ⟨.polynomial 22, [100, 65, 94, 30, 12, 101, 84], ⟨269, true, (190289/1000000)⟩⟩, ⟨.polynomial 23, [25, 102, 98, 71, 99, 26, 87], ⟨456, true, (104111/500000)⟩⟩, ⟨.polynomial 99, [56, 13, 45, 25, 3, 100, 61], ⟨136, true, (191571/1000000)⟩⟩]
def state76 : List Endpoint := [⟨136, true, (191571/1000000)⟩, ⟨456, true, (104111/500000)⟩, ⟨269, true, (190289/1000000)⟩, ⟨479, true, (22859/100000)⟩, ⟨137, true, (185281/1000000)⟩, ⟨79, true, (123403/1000000)⟩, ⟨37, true, (65537/250000)⟩, ⟨27, true, (236629/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨136, true, (191571/1000000)⟩, ⟨456, true, (104111/500000)⟩, ⟨269, true, (190289/1000000)⟩, ⟨479, true, (22859/100000)⟩, ⟨137, true, (185281/1000000)⟩, ⟨79, true, (123403/1000000)⟩, ⟨37, true, (65537/250000)⟩, ⟨27, true, (236629/1000000)⟩, ⟨346, true, (36099/250000)⟩, ⟨15, true, (13671/125000)⟩, ⟨569, true, (39863/200000)⟩, ⟨259, true, (289137/1000000)⟩, ⟨489, true, (197501/1000000)⟩, ⟨239, true, (166227/1000000)⟩, ⟨123, true, (114033/1000000)⟩, ⟨169, true, (179097/500000)⟩, ⟨156, true, (414653/1000000)⟩, ⟨138, true, (237353/500000)⟩, ⟨347, true, (223333/500000)⟩, ⟨129, true, (415563/1000000)⟩, ⟨249, true, (7117/12500)⟩, ⟨124, true, (735543/1000000)⟩, ⟨245, true, (194469/500000)⟩, ⟨56, true, (105001/250000)⟩, ⟨45, true, (96321/250000)⟩, ⟨35, true, (288291/500000)⟩, ⟨24, true, (252031/500000)⟩, ⟨237, true, (14037/125000)⟩, ⟨67, true, (147493/1000000)⟩, ⟨457, false, (122903/500000)⟩, ⟨347, false, (574381/1000000)⟩, ⟨26, true, (203469/1000000)⟩, ⟨267, true, (68879/500000)⟩, ⟨456, false, (326803/1000000)⟩, ⟨126, true, (119677/500000)⟩, ⟨468, true, (56733/500000)⟩, ⟨367, true, (13467/125000)⟩, ⟨368, true, (135061/1000000)⟩, ⟨579, true, (111181/1000000)⟩, ⟨169, false, (234701/500000)⟩, ⟨469, true, (294053/1000000)⟩, ⟨378, false, (92207/200000)⟩, ⟨167, true, (10777/100000)⟩, ⟨146, true, (403189/1000000)⟩, ⟨134, false, (848851/1000000)⟩, ⟨148, true, (429287/1000000)⟩, ⟨289, true, (102381/200000)⟩, ⟨49, true, (6571/15625)⟩, ⟨48, true, (145709/500000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 29, 30, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 49, 50, 53, 54, 57, 58, 64, 66, 67, 69, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 100, [45, 67, 17, 65, 62, 34, 44], ⟨268, true, (7829/62500)⟩⟩, ⟨.polynomial 144, [26, 64, 72, 14, 7, 12, 53], ⟨357, true, (4006/15625)⟩⟩, ⟨.polynomial 29, [26, 65, 73, 22, 74, 13, 54], ⟨457, true, (204699/1000000)⟩⟩, ⟨.polynomial 29, [27, 66, 74, 23, 75, 14, 32], ⟨29, true, (23529/50000)⟩⟩, ⟨.polynomial 29, [33, 56, 28, 67, 76, 15, 24], ⟨57, false, (133799/1000000)⟩⟩, ⟨.polynomial 29, [34, 57, 29, 68, 77, 16, 76], ⟨249, false, (204783/250000)⟩⟩, ⟨.polynomial 29, [35, 58, 30, 69, 77, 26, 17], ⟨47, false, (173339/1000000)⟩⟩, ⟨.polynomial 101, [16, 70, 77, 18, 78, 26, 59], ⟨157, true, (133977/1000000)⟩⟩]
def state77 : List Endpoint := [⟨157, true, (133977/1000000)⟩, ⟨47, false, (173339/1000000)⟩, ⟨249, false, (204783/250000)⟩, ⟨57, false, (133799/1000000)⟩, ⟨29, true, (23529/50000)⟩, ⟨457, true, (204699/1000000)⟩, ⟨357, true, (4006/15625)⟩, ⟨268, true, (7829/62500)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 31, [51, 71, 50, 28, 66, 10, 58], ⟨467, true, (210593/1000000)⟩⟩, ⟨.polynomial 32, [67, 55, 65, 29, 54, 72, 59], ⟨478, true, (253827/1000000)⟩⟩, ⟨.polynomial 145, [36, 71, 57, 77, 6, 18, 4], ⟨36, true, (23491/125000)⟩⟩, ⟨.polynomial 146, [46, 17, 79, 29, 59, 47, 52], ⟨46, true, (111359/500000)⟩⟩, ⟨.polynomial 147, [33, 48, 55, 39, 77, 16, 42], ⟨126, true, (246791/1000000)⟩⟩, ⟨.polynomial 104, [51, 0, 76, 29, 24, 55, 52], ⟨257, true, (206989/1000000)⟩⟩, ⟨.polynomial 124, [36, 56, 78, 72, 79, 6, 47], ⟨127, true, (48213/250000)⟩⟩, ⟨.polynomial 148, [22, 86, 1], ⟨25, true, (268309/500000)⟩⟩]
def state78 : List Endpoint := [⟨25, true, (268309/500000)⟩, ⟨127, true, (48213/250000)⟩, ⟨257, true, (206989/1000000)⟩, ⟨126, true, (246791/1000000)⟩, ⟨46, true, (111359/500000)⟩, ⟨36, true, (23491/125000)⟩, ⟨478, true, (253827/1000000)⟩, ⟨467, true, (210593/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 42, [5, 84, 53], ⟨38, true, (415989/1000000)⟩⟩, ⟨.polynomial 44, [89, 88, 14], ⟨45, true, (390699/1000000)⟩⟩, ⟨.polynomial 149, [11, 13, 47], ⟨45, false, (34559/62500)⟩⟩, ⟨.polynomial 45, [91, 24, 22], ⟨49, true, (444993/1000000)⟩⟩, ⟨.polynomial 48, [85, 84, 21], ⟨245, true, (197111/500000)⟩⟩, ⟨.polynomial 150, [86, 8, 64], ⟨124, true, (37149/50000)⟩⟩, ⟨.polynomial 49, [87, 54, 13], ⟨247, true, (441351/1000000)⟩⟩, ⟨.polynomial 139, [31, 23, 66], ⟨134, true, (184789/250000)⟩⟩]
def state79 : List Endpoint := [⟨134, true, (184789/250000)⟩, ⟨247, true, (441351/1000000)⟩, ⟨124, true, (37149/50000)⟩, ⟨245, true, (197111/500000)⟩, ⟨49, true, (444993/1000000)⟩, ⟨45, false, (34559/62500)⟩, ⟨45, true, (390699/1000000)⟩, ⟨38, true, (415989/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨134, true, (184789/250000)⟩, ⟨247, true, (441351/1000000)⟩, ⟨124, true, (37149/50000)⟩, ⟨245, true, (197111/500000)⟩, ⟨49, true, (444993/1000000)⟩, ⟨45, false, (34559/62500)⟩, ⟨45, true, (390699/1000000)⟩, ⟨38, true, (415989/1000000)⟩, ⟨25, true, (268309/500000)⟩, ⟨127, true, (48213/250000)⟩, ⟨46, true, (111359/500000)⟩, ⟨36, true, (23491/125000)⟩, ⟨478, true, (253827/1000000)⟩, ⟨467, true, (210593/1000000)⟩, ⟨157, true, (133977/1000000)⟩, ⟨457, true, (204699/1000000)⟩, ⟨357, true, (4006/15625)⟩, ⟨268, true, (7829/62500)⟩, ⟨136, true, (191571/1000000)⟩, ⟨479, true, (22859/100000)⟩, ⟨137, true, (185281/1000000)⟩, ⟨79, true, (123403/1000000)⟩, ⟨27, true, (236629/1000000)⟩, ⟨346, true, (36099/250000)⟩, ⟨569, true, (39863/200000)⟩, ⟨259, true, (289137/1000000)⟩, ⟨489, true, (197501/1000000)⟩, ⟨123, true, (114033/1000000)⟩, ⟨169, true, (179097/500000)⟩, ⟨56, true, (105001/250000)⟩, ⟨237, true, (14037/125000)⟩, ⟨67, true, (147493/1000000)⟩, ⟨26, true, (203469/1000000)⟩, ⟨367, true, (13467/125000)⟩, ⟨469, true, (294053/1000000)⟩, ⟨167, true, (10777/100000)⟩, ⟨134, false, (848851/1000000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 21, 22, 23, 24, 27, 28, 29, 31, 32, 34, 35, 36, 38, 39, 47, 51, 52, 55, 60, 64, 66, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 139, [36, 23, 18], ⟨146, false, (128221/250000)⟩⟩, ⟨.polynomial 54, [24, 34, 14], ⟨347, true, (18509/40000)⟩⟩, ⟨.polynomial 55, [25, 51, 36], ⟨349, true, (531449/1000000)⟩⟩, ⟨.polynomial 151, [19, 23, 17], ⟨135, true, (287821/500000)⟩⟩, ⟨.polynomial 141, [3, 17, 39], ⟨147, false, (194521/1000000)⟩⟩, ⟨.polynomial 58, [51, 17, 49], ⟨148, true, (439827/1000000)⟩⟩, ⟨.polynomial 142, [21, 1], ⟨145, true, (6631/40000)⟩⟩, ⟨.polynomial 68, [0], ⟨134, false, (33369/40000)⟩⟩]
def state80 : List Endpoint := [⟨134, false, (33369/40000)⟩, ⟨145, true, (6631/40000)⟩, ⟨148, true, (439827/1000000)⟩, ⟨147, false, (194521/1000000)⟩, ⟨135, true, (287821/500000)⟩, ⟨349, true, (531449/1000000)⟩, ⟨347, true, (18509/40000)⟩, ⟨146, false, (128221/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 68, [8], ⟨145, false, (65211/250000)⟩⟩, ⟨.polynomial 152, [5], ⟨345, false, (212179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [53, 63, 20, 42, 52, 15], ⟨56, false, (111317/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 64, 21, 43, 18, 65, 61], ⟨368, true, (136533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 29, 68, 44, 18, 15, 60], ⟨456, true, (104423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [54, 30, 69, 45, 71, 22, 57], ⟨167, true, (109473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,5, false⟩, [54, 65, 35, 36, 22, 39], ⟨257, true, (13087/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [55, 66, 36, 37, 21, 18, 62], ⟨457, true, (8311/40000)⟩⟩]
def state81 : List Endpoint := [⟨457, true, (8311/40000)⟩, ⟨257, true, (13087/62500)⟩, ⟨167, true, (109473/1000000)⟩, ⟨456, true, (104423/500000)⟩, ⟨368, true, (136533/1000000)⟩, ⟨56, false, (111317/200000)⟩, ⟨345, false, (212179/500000)⟩, ⟨145, false, (65211/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [56, 67, 37, 38, 45, 68, 40], ⟨567, true, (191337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [56, 5, 73, 28, 78, 17, 11], ⟨146, true, (82719/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [57, 6, 74, 29, 78, 16, 30], ⟨467, true, (212093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 7, 75, 30, 23, 16, 45], ⟨469, true, (79259/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 3, 51, 79, 77, 65, 48], ⟨179, true, (137311/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [59, 0, 72, 30, 76, 39, 70], ⟨367, true, (109563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [14, 4, 40, 45, 14], ⟨146, false, (249129/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 69, 43, 21, 15], ⟨347, false, (69493/125000)⟩⟩]
def state82 : List Endpoint := [⟨347, false, (69493/125000)⟩, ⟨146, false, (249129/500000)⟩, ⟨367, true, (109563/1000000)⟩, ⟨179, true, (137311/1000000)⟩, ⟨469, true, (79259/250000)⟩, ⟨467, true, (212093/1000000)⟩, ⟨146, true, (82719/200000)⟩, ⟨567, true, (191337/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨347, false, (69493/125000)⟩, ⟨146, false, (249129/500000)⟩, ⟨367, true, (109563/1000000)⟩, ⟨469, true, (79259/250000)⟩, ⟨467, true, (212093/1000000)⟩, ⟨457, true, (8311/40000)⟩, ⟨257, true, (13087/62500)⟩, ⟨167, true, (109473/1000000)⟩, ⟨456, true, (104423/500000)⟩, ⟨345, false, (212179/500000)⟩, ⟨145, false, (65211/250000)⟩, ⟨134, false, (33369/40000)⟩, ⟨347, true, (18509/40000)⟩, ⟨247, true, (441351/1000000)⟩, ⟨124, true, (37149/50000)⟩, ⟨127, true, (48213/250000)⟩, ⟨157, true, (133977/1000000)⟩, ⟨479, true, (22859/100000)⟩, ⟨137, true, (185281/1000000)⟩, ⟨346, true, (36099/250000)⟩, ⟨123, true, (114033/1000000)⟩, ⟨237, true, (14037/125000)⟩, ⟨349, false, (812079154241/1000000000000)⟩, ⟨29, false, (141270347827/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 4, 5, 8, 9, 10, 11, 14, 15, 16, 22, 25, 26, 33, 38, 43, 44, 47, 51, 54, 61, 64, 69, 70, 71, 73, 75, 76, 77, 83, 84] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 25, 18, 12, 9, 10], ⟨457, false, (239411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 5, 3, 20, 21, 15, 16], ⟨126, true, (129227/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [2, 6, 4, 21, 11, 1], ⟨456, false, (292691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [25, 6, 30, 22, 24, 16, 31], ⟨267, true, (70213/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [5, 11, 8, 29, 18, 2], ⟨127, true, (211481/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [6, 12, 9, 30, 15, 2], ⟨457, false, (53707/250000)⟩⟩, ⟨.polynomial 73, [38, 37, 11], ⟨45, true, (15751/40000)⟩⟩, ⟨.polynomial 78, [37, 36, 15], ⟨245, true, (197423/500000)⟩⟩]
def state83 : List Endpoint := [⟨245, true, (197423/500000)⟩, ⟨45, true, (15751/40000)⟩, ⟨457, false, (53707/250000)⟩, ⟨127, true, (211481/1000000)⟩, ⟨267, true, (70213/500000)⟩, ⟨456, false, (292691/1000000)⟩, ⟨126, true, (129227/500000)⟩, ⟨457, false, (239411/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 80, [38, 4, 12], ⟨247, true, (445519/1000000)⟩⟩, ⟨.polynomial 115, [15, 4, 25], ⟨125, true, (11097/20000)⟩⟩, ⟨.polynomial 153, [2, 27, 1, 36, 4], ⟨249, true, (613007/1000000)⟩⟩, ⟨.polynomial 13, [3, 35, 1, 37, 21], ⟨259, true, (338599/1000000)⟩⟩, ⟨.polynomial 29, [6, 35, 43, 1, 44, 0, 40], ⟨45, false, (8843/25000)⟩⟩]
def state84 : List Endpoint := [⟨45, false, (8843/25000)⟩, ⟨259, true, (338599/1000000)⟩, ⟨249, true, (613007/1000000)⟩, ⟨125, true, (11097/20000)⟩, ⟨247, true, (445519/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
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
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  exact false_of_endpoints (index := areaIndex (0,4,5))
    (l := 6) (u := 0) (low := (15751/40000)) (high := (8843/25000))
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmmmpppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpppmm
