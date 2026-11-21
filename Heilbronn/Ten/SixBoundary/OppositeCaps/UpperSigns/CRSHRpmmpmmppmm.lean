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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmpmmppm

/-! The scalar contradiction of the CR/SH route Rpmmpmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmppmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((3142067487/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1476338863/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((20329600031/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-7459681621/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1115056467/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((5649213111/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((19097875179/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1221019611/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((16453/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-8713161789/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,2) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht18 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨169, false, (7481157431/12500000000)⟩, ⟨158, false, (103463153201/125000000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (23453/50000)⟩, ⟨135, false, (433693/500000)⟩, ⟨349, false, (80531541847/100000000000)⟩, ⟨134, false, (21228055857/25000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨125, false, (165531529323/200000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨28, false, (510045539731/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (31972518459/100000000000)⟩, ⟨249, true, (183376615327/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (1476338863/12500000000)⟩, ⟨35, true, (26547/50000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (7481157431/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((7481157431/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (103463153201/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((103463153201/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (10998515797/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((10998515797/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (56786847329/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((56786847329/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (23453/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((23453/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (433693/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((433693/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (80531541847/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((80531541847/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (21228055857/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((21228055857/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23453/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23453/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437987/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437987/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (109837213233/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((109837213233/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52141938267/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52141938267/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (412533105101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((412533105101/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (165531529323/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((165531529323/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437987/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437987/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217218256503/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217218256503/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (874893/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((874893/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (374893/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((374893/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (2032376439/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((2032376439/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (874893/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((874893/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (162588469849/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((162588469849/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (418869699681/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((418869699681/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51718117383/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51718117383/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (268185583393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((268185583393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (389181593463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((389181593463/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (549663231513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((549663231513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (510045539731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((510045539731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (663442890421/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((663442890421/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26547/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26547/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (43213152671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-43213152671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (66307/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-66307/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (31972518459/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-31972518459/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (183376615327/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-183376615327/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (89999751757/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-89999751757/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (1476338863/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1476338863/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (26547/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26547/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(1,[58, 269]), (-1,[589, 26]), (-1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,0,2,5,8⟩
def clause : Clause := [[(-1,[29, 589]), (-1,[59, 289]), (1,[89, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(-1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 79, 50], ⟨39, true, (304107/1000000)⟩⟩, ⟨.polynomial 1, [97, 87, 95, 92, 30], ⟨13, true, (21833/200000)⟩⟩, ⟨.polynomial 2, [98, 80, 94, 91, 26], ⟨28, true, (109353/1000000)⟩⟩, ⟨.polynomial 3, [99, 67, 95, 77, 31], ⟨239, true, (101743/1000000)⟩⟩, ⟨.polynomial 4, [100, 60, 95, 78, 29], ⟨235, true, (108183/1000000)⟩⟩, ⟨.polynomial 5, [99, 54, 91, 77, 20], ⟨14, true, (91521/500000)⟩⟩, ⟨.polynomial 6, [78, 48, 75, 51, 9], ⟨127, true, (126057/1000000)⟩⟩, ⟨.polynomial 7, [69, 49, 64, 52, 10], ⟨137, true, (78861/500000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (78861/500000)⟩, ⟨127, true, (126057/1000000)⟩, ⟨14, true, (91521/500000)⟩, ⟨235, true, (108183/1000000)⟩, ⟨239, true, (101743/1000000)⟩, ⟨28, true, (109353/1000000)⟩, ⟨13, true, (21833/200000)⟩, ⟨39, true, (304107/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 46, 86, 55, 29], ⟨489, true, (25857/250000)⟩⟩, ⟨.polynomial 9, [89, 42, 87, 45, 28], ⟨689, true, (60343/500000)⟩⟩, ⟨.polynomial 10, [102, 56, 94, 80, 33], ⟨259, true, (30623/200000)⟩⟩, ⟨.polynomial 11, [90, 75, 89, 76, 38], ⟨789, true, (82313/500000)⟩⟩, ⟨.polynomial 12, [11, 58, 96, 70, 35], ⟨359, true, (126677/1000000)⟩⟩, ⟨.polynomial 13, [97, 4, 91, 59, 36], ⟨589, true, (1742/15625)⟩⟩, ⟨.polynomial 14, [49, 91, 66, 86, 69, 85, 30], ⟨136, true, (13377/125000)⟩⟩, ⟨.polynomial 15, [1, 108, 93, 83, 99, 82, 36], ⟨269, true, (115279/1000000)⟩⟩]
def state1 : List Endpoint := [⟨269, true, (115279/1000000)⟩, ⟨136, true, (13377/125000)⟩, ⟨589, true, (1742/15625)⟩, ⟨359, true, (126677/1000000)⟩, ⟨789, true, (82313/500000)⟩, ⟨259, true, (30623/200000)⟩, ⟨689, true, (60343/500000)⟩, ⟨489, true, (25857/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 81, 58, 86, 61, 5, 28], ⟨457, true, (135281/1000000)⟩⟩, ⟨.polynomial 17, [14, 69, 95, 92, 109, 70, 28], ⟨36, true, (11491/100000)⟩⟩, ⟨.polynomial 18, [54, 17, 98, 73, 100, 70, 22], ⟨16, true, (116197/1000000)⟩⟩, ⟨.polynomial 19, [84, 13, 98, 91, 111, 64, 21], ⟨27, true, (77119/500000)⟩⟩, ⟨.polynomial 20, [59, 92, 85, 69, 9, 65, 22], ⟨257, true, (149177/1000000)⟩⟩, ⟨.polynomial 21, [7, 109, 99, 69, 105, 65, 42], ⟨469, true, (115279/1000000)⟩⟩, ⟨.polynomial 22, [113, 67, 108, 82, 20, 5, 29], ⟨47, true, (81847/500000)⟩⟩, ⟨.polynomial 23, [110, 64, 14, 109, 101, 72, 24], ⟨49, true, (150071/500000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (150071/500000)⟩, ⟨47, true, (81847/500000)⟩, ⟨469, true, (115279/1000000)⟩, ⟨257, true, (149177/1000000)⟩, ⟨27, true, (77119/500000)⟩, ⟨16, true, (116197/1000000)⟩, ⟨36, true, (11491/100000)⟩, ⟨457, true, (135281/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [119, 67, 18, 92, 118, 72, 41], ⟨56, true, (59567/500000)⟩⟩, ⟨.polynomial 25, [112, 60, 16, 6, 1, 61, 43], ⟨146, true, (134613/1000000)⟩⟩, ⟨.polynomial 26, [113, 60, 17, 109, 104, 71, 49], ⟨178, true, (119497/1000000)⟩⟩, ⟨.polynomial 27, [118, 64, 113, 81, 25, 67, 34], ⟨67, true, (19709/200000)⟩⟩, ⟨.polynomial 28, [91, 64, 77, 81, 85, 72, 37], ⟨568, true, (103233/1000000)⟩⟩, ⟨.polynomial 29, [125, 68, 24, 108, 120, 94, 58], ⟨379, true, (98677/1000000)⟩⟩, ⟨.polynomial 30, [103, 64, 79, 95, 102, 69, 45], ⟨479, true, (7079/62500)⟩⟩, ⟨.polynomial 31, [11, 110, 96], ⟨29, true, (170119/500000)⟩⟩]
def state3 : List Endpoint := [⟨29, true, (170119/500000)⟩, ⟨479, true, (7079/62500)⟩, ⟨379, true, (98677/1000000)⟩, ⟨568, true, (103233/1000000)⟩, ⟨67, true, (19709/200000)⟩, ⟨178, true, (119497/1000000)⟩, ⟨146, true, (134613/1000000)⟩, ⟨56, true, (59567/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨29, true, (170119/500000)⟩, ⟨479, true, (7079/62500)⟩, ⟨379, true, (98677/1000000)⟩, ⟨568, true, (103233/1000000)⟩, ⟨67, true, (19709/200000)⟩, ⟨178, true, (119497/1000000)⟩, ⟨146, true, (134613/1000000)⟩, ⟨56, true, (59567/500000)⟩, ⟨47, true, (81847/500000)⟩, ⟨469, true, (115279/1000000)⟩, ⟨257, true, (149177/1000000)⟩, ⟨27, true, (77119/500000)⟩, ⟨16, true, (116197/1000000)⟩, ⟨36, true, (11491/100000)⟩, ⟨457, true, (135281/1000000)⟩, ⟨269, true, (115279/1000000)⟩, ⟨136, true, (13377/125000)⟩, ⟨589, true, (1742/15625)⟩, ⟨359, true, (126677/1000000)⟩, ⟨789, true, (82313/500000)⟩, ⟨689, true, (60343/500000)⟩, ⟨489, true, (25857/250000)⟩, ⟨137, true, (78861/500000)⟩, ⟨127, true, (126057/1000000)⟩, ⟨235, true, (108183/1000000)⟩, ⟨239, true, (101743/1000000)⟩, ⟨28, true, (109353/1000000)⟩, ⟨169, false, (7481157431/12500000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (23453/50000)⟩, ⟨135, false, (433693/500000)⟩, ⟨349, false, (80531541847/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (183376615327/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 66, 68, 71, 74, 76, 77, 78, 79, 83, 84, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 123, 126, 127, 128] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 92, 68], ⟨34, true, (30091/100000)⟩⟩, ⟨.polynomial 33, [9, 85, 2], ⟨49, true, (184979/500000)⟩⟩, ⟨.polynomial 34, [14, 87, 58], ⟨18, true, (302197/1000000)⟩⟩, ⟨.polynomial 35, [7, 87, 56], ⟨69, true, (56909/200000)⟩⟩, ⟨.polynomial 36, [89, 46, 24], ⟨69, false, (661207/1000000)⟩⟩, ⟨.polynomial 37, [89, 47, 24], ⟨78, false, (617267/1000000)⟩⟩, ⟨.polynomial 38, [16, 29, 64], ⟨125, true, (184117/500000)⟩⟩, ⟨.polynomial 39, [30, 78, 62], ⟨129, true, (312057/1000000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (312057/1000000)⟩, ⟨125, true, (184117/500000)⟩, ⟨78, false, (617267/1000000)⟩, ⟨69, false, (661207/1000000)⟩, ⟨69, true, (56909/200000)⟩, ⟨18, true, (302197/1000000)⟩, ⟨49, true, (184979/500000)⟩, ⟨34, true, (30091/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 23, 28], ⟨289, true, (65793/200000)⟩⟩, ⟨.polynomial 41, [77, 73, 18], ⟨349, true, (301279/1000000)⟩⟩, ⟨.polynomial 42, [32, 12, 65], ⟨139, true, (349399/1000000)⟩⟩, ⟨.polynomial 43, [25, 71, 69], ⟨145, true, (321281/1000000)⟩⟩, ⟨.polynomial 44, [72, 13, 67], ⟨149, true, (4676/15625)⟩⟩, ⟨.polynomial 45, [104, 65], ⟨248, true, (98061/1000000)⟩⟩, ⟨.polynomial 46, [14, 9], ⟨26, true, (15041/125000)⟩⟩, ⟨.polynomial 47, [11, 66], ⟨269, true, (131657/1000000)⟩⟩]
def state5 : List Endpoint := [⟨269, true, (131657/1000000)⟩, ⟨26, true, (15041/125000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨149, true, (4676/15625)⟩, ⟨145, true, (321281/1000000)⟩, ⟨139, true, (349399/1000000)⟩, ⟨349, true, (301279/1000000)⟩, ⟨289, true, (65793/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [79, 10], ⟨38, true, (55327/500000)⟩⟩, ⟨.polynomial 49, [9, 44], ⟨126, true, (32373/250000)⟩⟩, ⟨.polynomial 50, [108], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 51, [7], ⟨134, false, (678719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [71, 91, 104, 31, 46, 62], ⟨78, false, (560337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [72, 92, 105, 32, 73, 61], ⟨247, false, (138361/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [73, 93, 106, 33, 115, 46, 40], ⟨357, true, (1849/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [74, 94, 107, 34, 36, 103, 87], ⟨367, true, (96707/1000000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (96707/1000000)⟩, ⟨357, true, (1849/10000)⟩, ⟨247, false, (138361/200000)⟩, ⟨78, false, (560337/1000000)⟩, ⟨134, false, (678719/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨126, true, (32373/250000)⟩, ⟨38, true, (55327/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [75, 95, 108, 35, 115, 10, 45], ⟨478, true, (6509/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [76, 96, 109, 36, 23, 100], ⟨479, true, (124647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [77, 97, 110, 37, 109, 17], ⟨789, true, (4327/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [77, 95, 119, 40, 114, 49, 87], ⟨167, true, (100733/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 31, 113, 35, 124, 52, 107], ⟨236, true, (94613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,3, false⟩, [73, 86, 113, 118, 125, 53, 54], ⟨237, true, (96421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [74, 87, 114, 119, 15, 104, 14], ⟨267, true, (20487/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [74, 87, 116, 43, 39, 91, 6], ⟨467, true, (10753/100000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (10753/100000)⟩, ⟨267, true, (20487/200000)⟩, ⟨237, true, (96421/1000000)⟩, ⟨236, true, (94613/1000000)⟩, ⟨167, true, (100733/1000000)⟩, ⟨789, true, (4327/25000)⟩, ⟨479, true, (124647/1000000)⟩, ⟨478, true, (6509/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [75, 88, 117, 44, 30, 19, 53], ⟨469, true, (160777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [12, 87, 118, 37, 116, 6], ⟨689, true, (14391/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 40, 16, 110, 71, 62], ⟨169, false, (9819/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [13, 3, 4, 111, 114, 101, 98], ⟨368, true, (29501/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [75, 39, 109, 110, 36, 124, 119], ⟨69, true, (1042/3125)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [76, 40, 110, 111, 108, 94, 10], ⟨679, true, (51013/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [76, 94, 111, 20, 116, 26, 100], ⟨456, true, (139181/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [76, 94, 110, 62, 117, 27, 100], ⟨457, true, (81577/500000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (81577/500000)⟩, ⟨456, true, (139181/1000000)⟩, ⟨679, true, (51013/500000)⟩, ⟨69, true, (1042/3125)⟩, ⟨368, true, (29501/250000)⟩, ⟨169, false, (9819/20000)⟩, ⟨689, true, (14391/100000)⟩, ⟨469, true, (160777/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨457, true, (81577/500000)⟩, ⟨456, true, (139181/1000000)⟩, ⟨679, true, (51013/500000)⟩, ⟨69, true, (1042/3125)⟩, ⟨368, true, (29501/250000)⟩, ⟨169, false, (9819/20000)⟩, ⟨689, true, (14391/100000)⟩, ⟨469, true, (160777/1000000)⟩, ⟨237, true, (96421/1000000)⟩, ⟨236, true, (94613/1000000)⟩, ⟨167, true, (100733/1000000)⟩, ⟨789, true, (4327/25000)⟩, ⟨479, true, (124647/1000000)⟩, ⟨478, true, (6509/50000)⟩, ⟨367, true, (96707/1000000)⟩, ⟨357, true, (1849/10000)⟩, ⟨247, false, (138361/200000)⟩, ⟨78, false, (560337/1000000)⟩, ⟨134, false, (678719/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨38, true, (55327/500000)⟩, ⟨269, true, (131657/1000000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨149, true, (4676/15625)⟩, ⟨139, true, (349399/1000000)⟩, ⟨349, true, (301279/1000000)⟩, ⟨129, true, (312057/1000000)⟩, ⟨125, true, (184117/500000)⟩, ⟨18, true, (302197/1000000)⟩, ⟨34, true, (30091/100000)⟩, ⟨29, true, (170119/500000)⟩, ⟨379, true, (98677/1000000)⟩, ⟨178, true, (119497/1000000)⟩, ⟨146, true, (134613/1000000)⟩, ⟨47, true, (81847/500000)⟩, ⟨257, true, (149177/1000000)⟩, ⟨136, true, (13377/125000)⟩, ⟨589, true, (1742/15625)⟩, ⟨489, true, (25857/250000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (23453/50000)⟩, ⟨135, false, (433693/500000)⟩, ⟨349, false, (80531541847/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 37, 39, 40, 42, 45, 46, 48, 50, 56, 57, 61, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 91, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [46, 7, 69, 73, 98, 97, 30], ⟨26, true, (143031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [47, 8, 70, 74, 84, 82, 27], ⟨126, true, (39881/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [47, 66, 41, 17, 46, 45], ⟨378, false, (115169/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [46, 65, 7, 39, 75, 69, 16], ⟨467, true, (30959/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [47, 66, 8, 40, 29, 27, 42], ⟨469, true, (81793/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [47, 11, 74, 9, 24, 33, 93], ⟨16, true, (159989/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [48, 12, 75, 10, 14, 83, 82], ⟨267, true, (118783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 71, 73, 7, 36, 102, 26], ⟨37, true, (40481/125000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (40481/125000)⟩, ⟨267, true, (118783/1000000)⟩, ⟨16, true, (159989/1000000)⟩, ⟨469, true, (81793/500000)⟩, ⟨467, true, (30959/250000)⟩, ⟨378, false, (115169/200000)⟩, ⟨126, true, (39881/250000)⟩, ⟨26, true, (143031/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [49, 72, 74, 8, 89, 35], ⟨127, true, (67001/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 73, 75, 9, 56, 27], ⟨347, false, (53323/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [51, 74, 76, 10, 77, 50], ⟨479, false, (354573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [51, 72, 23, 77, 108, 107, 41], ⟨27, true, (83133/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [52, 73, 24, 78, 106, 6, 15], ⟨67, true, (29769/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [53, 74, 25, 79, 106, 41, 98], ⟨78, true, (8861/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [54, 75, 26, 80, 79, 76, 20], ⟨678, true, (101609/1000000)⟩⟩, ⟨.polynomial 52, [100, 75], ⟨289, true, (398403/1000000)⟩⟩]
def state10 : List Endpoint := [⟨289, true, (398403/1000000)⟩, ⟨678, true, (101609/1000000)⟩, ⟨78, true, (8861/25000)⟩, ⟨67, true, (29769/200000)⟩, ⟨27, true, (83133/500000)⟩, ⟨479, false, (354573/1000000)⟩, ⟨347, false, (53323/100000)⟩, ⟨127, true, (67001/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [15, 110, 96], ⟨24, true, (329031/1000000)⟩⟩, ⟨.polynomial 54, [5, 103, 93], ⟨29, true, (176133/500000)⟩⟩, ⟨.polynomial 0, [10, 104, 49], ⟨39, true, (20621/40000)⟩⟩, ⟨.polynomial 55, [53, 105, 31], ⟨49, true, (381341/1000000)⟩⟩, ⟨.polynomial 56, [14, 107, 82], ⟨18, true, (345989/1000000)⟩⟩, ⟨.polynomial 57, [8, 107, 23], ⟨69, true, (343871/1000000)⟩⟩, ⟨.polynomial 58, [102, 101, 23], ⟨245, true, (325181/1000000)⟩⟩, ⟨.polynomial 59, [103, 44, 18], ⟨249, true, (388243/1000000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (388243/1000000)⟩, ⟨245, true, (325181/1000000)⟩, ⟨69, true, (343871/1000000)⟩, ⟨18, true, (345989/1000000)⟩, ⟨49, true, (381341/1000000)⟩, ⟨39, true, (20621/40000)⟩, ⟨29, true, (176133/500000)⟩, ⟨24, true, (329031/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [59, 15, 88], ⟨125, true, (376179/1000000)⟩⟩, ⟨.polynomial 61, [23, 103, 87], ⟨128, true, (86381/250000)⟩⟩, ⟨.polynomial 62, [17, 102, 87], ⟨129, true, (160001/500000)⟩⟩, ⟨.polynomial 63, [100, 41, 23], ⟨347, true, (313543/1000000)⟩⟩, ⟨.polynomial 64, [101, 97, 23], ⟨349, true, (174793/500000)⟩⟩, ⟨.polynomial 65, [65, 33, 91], ⟨138, true, (15901/50000)⟩⟩, ⟨.polynomial 66, [44, 34, 15], ⟨378, true, (1977/6250)⟩⟩, ⟨.polynomial 67, [35, 100, 37], ⟨389, true, (177457/500000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (177457/500000)⟩, ⟨378, true, (1977/6250)⟩, ⟨138, true, (15901/50000)⟩, ⟨349, true, (174793/500000)⟩, ⟨347, true, (313543/1000000)⟩, ⟨129, true, (160001/500000)⟩, ⟨128, true, (86381/250000)⟩, ⟨125, true, (376179/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [32, 98, 96], ⟨145, true, (174577/500000)⟩⟩, ⟨.polynomial 69, [99, 45, 94], ⟨149, true, (310647/1000000)⟩⟩, ⟨.polynomial 70, [44, 95, 36], ⟨169, true, (295759/1000000)⟩⟩, ⟨.polynomial 71, [67, 96, 46], ⟨189, true, (385577/1000000)⟩⟩, ⟨.polynomial 2, [134, 121, 18, 56, 94], ⟨28, true, (125103/1000000)⟩⟩, ⟨.polynomial 72, [135, 7, 56, 119, 96], ⟨123, true, (20703/200000)⟩⟩, ⟨.polynomial 73, [136, 6, 19, 120, 97], ⟨239, true, (150923/1000000)⟩⟩, ⟨.polynomial 74, [134, 6, 131, 114, 84], ⟨45, true, (128189/500000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (128189/500000)⟩, ⟨239, true, (150923/1000000)⟩, ⟨123, true, (20703/200000)⟩, ⟨28, true, (125103/1000000)⟩, ⟨189, true, (385577/1000000)⟩, ⟨169, true, (295759/1000000)⟩, ⟨149, true, (310647/1000000)⟩, ⟨145, true, (174577/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨45, true, (128189/500000)⟩, ⟨239, true, (150923/1000000)⟩, ⟨123, true, (20703/200000)⟩, ⟨28, true, (125103/1000000)⟩, ⟨189, true, (385577/1000000)⟩, ⟨169, true, (295759/1000000)⟩, ⟨149, true, (310647/1000000)⟩, ⟨145, true, (174577/500000)⟩, ⟨378, true, (1977/6250)⟩, ⟨349, true, (174793/500000)⟩, ⟨347, true, (313543/1000000)⟩, ⟨129, true, (160001/500000)⟩, ⟨128, true, (86381/250000)⟩, ⟨125, true, (376179/1000000)⟩, ⟨249, true, (388243/1000000)⟩, ⟨245, true, (325181/1000000)⟩, ⟨69, true, (343871/1000000)⟩, ⟨18, true, (345989/1000000)⟩, ⟨49, true, (381341/1000000)⟩, ⟨39, true, (20621/40000)⟩, ⟨29, true, (176133/500000)⟩, ⟨24, true, (329031/1000000)⟩, ⟨289, true, (398403/1000000)⟩, ⟨678, true, (101609/1000000)⟩, ⟨78, true, (8861/25000)⟩, ⟨67, true, (29769/200000)⟩, ⟨479, false, (354573/1000000)⟩, ⟨347, false, (53323/100000)⟩, ⟨37, true, (40481/125000)⟩, ⟨267, true, (118783/1000000)⟩, ⟨469, true, (81793/500000)⟩, ⟨467, true, (30959/250000)⟩, ⟨378, false, (115169/200000)⟩, ⟨126, true, (39881/250000)⟩, ⟨457, true, (81577/500000)⟩, ⟨456, true, (139181/1000000)⟩, ⟨368, true, (29501/250000)⟩, ⟨169, false, (9819/20000)⟩, ⟨236, true, (94613/1000000)⟩, ⟨167, true, (100733/1000000)⟩, ⟨478, true, (6509/50000)⟩, ⟨247, false, (138361/200000)⟩, ⟨78, false, (560337/1000000)⟩, ⟨134, false, (678719/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨139, true, (349399/1000000)⟩, ⟨146, true, (134613/1000000)⟩, ⟨589, true, (1742/15625)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 37, 38, 40, 41, 44, 45, 49, 50, 53, 56, 57, 58, 59, 62, 64, 73, 77, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [44, 7, 96, 81, 54], ⟨14, true, (50261/200000)⟩⟩, ⟨.polynomial 6, [87, 73, 14, 75, 52], ⟨127, true, (135303/1000000)⟩⟩, ⟨.polynomial 8, [99, 50, 91, 78, 65], ⟨489, true, (27331/250000)⟩⟩, ⟨.polynomial 76, [22, 86, 93, 4, 71], ⟨379, true, (112759/1000000)⟩⟩, ⟨.polynomial 77, [22, 87, 94, 18, 72], ⟨479, true, (130209/1000000)⟩⟩, ⟨.polynomial 78, [25, 53, 99, 27, 66], ⟨259, true, (85969/500000)⟩⟩, ⟨.polynomial 11, [96, 28, 95, 89, 74], ⟨789, true, (46207/250000)⟩⟩, ⟨.polynomial 13, [101, 4, 96, 82, 72], ⟨589, true, (28363/250000)⟩⟩]
def state14 : List Endpoint := [⟨589, true, (28363/250000)⟩, ⟨789, true, (46207/250000)⟩, ⟨259, true, (85969/500000)⟩, ⟨479, true, (130209/1000000)⟩, ⟨379, true, (112759/1000000)⟩, ⟨489, true, (27331/250000)⟩, ⟨127, true, (135303/1000000)⟩, ⟨14, true, (50261/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [13, 96, 85, 94, 54, 93, 68], ⟨136, true, (11627/100000)⟩⟩, ⟨.polynomial 79, [49, 47, 17, 94, 88, 38, 36], ⟨268, true, (12373/125000)⟩⟩, ⟨.polynomial 80, [10, 1, 45, 54, 108, 88, 53], ⟨56, true, (173883/1000000)⟩⟩, ⟨.polynomial 17, [14, 88, 100, 49, 31, 47, 67], ⟨36, true, (67847/500000)⟩⟩, ⟨.polynomial 81, [24, 89, 16, 50, 23, 48, 68], ⟨136, true, (121437/1000000)⟩⟩, ⟨.polynomial 18, [83, 32, 104, 59, 30, 90, 65], ⟨16, true, (16321/100000)⟩⟩, ⟨.polynomial 19, [97, 13, 104, 100, 34, 88, 64], ⟨27, true, (178173/1000000)⟩⟩, ⟨.polynomial 82, [53, 21, 92, 101, 16, 62, 58], ⟨269, true, (134897/1000000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (134897/1000000)⟩, ⟨27, true, (178173/1000000)⟩, ⟨16, true, (16321/100000)⟩, ⟨136, true, (121437/1000000)⟩, ⟨36, true, (67847/500000)⟩, ⟨56, true, (173883/1000000)⟩, ⟨268, true, (12373/125000)⟩, ⟨136, true, (11627/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [87, 102, 99, 23, 10, 90, 66], ⟨257, true, (2566/15625)⟩⟩, ⟨.polynomial 22, [116, 91, 113, 27, 61, 51, 71], ⟨47, true, (210259/1000000)⟩⟩, ⟨.polynomial 26, [115, 87, 15, 111, 107, 92, 83], ⟨178, true, (15019/125000)⟩⟩, ⟨.polynomial 28, [101, 89, 26, 55, 97, 92, 62], ⟨568, true, (75813/500000)⟩⟩, ⟨.polynomial 31, [5, 110, 103], ⟨29, true, (364173/1000000)⟩⟩, ⟨.polynomial 32, [9, 119, 101], ⟨34, true, (160847/500000)⟩⟩, ⟨.polynomial 83, [50, 112, 18], ⟨39, true, (529607/1000000)⟩⟩, ⟨.polynomial 33, [5, 113, 18], ⟨49, true, (108367/250000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (108367/250000)⟩, ⟨39, true, (529607/1000000)⟩, ⟨34, true, (160847/500000)⟩, ⟨29, true, (364173/1000000)⟩, ⟨568, true, (75813/500000)⟩, ⟨178, true, (15019/125000)⟩, ⟨47, true, (210259/1000000)⟩, ⟨257, true, (2566/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 84, [13, 115, 4], ⟨58, true, (418509/1000000)⟩⟩, ⟨.polynomial 34, [11, 116, 95], ⟨18, true, (34921/100000)⟩⟩, ⟨.polynomial 85, [111, 10, 56], ⟨249, true, (391483/1000000)⟩⟩, ⟨.polynomial 38, [10, 25, 99], ⟨125, true, (392527/1000000)⟩⟩, ⟨.polynomial 86, [61, 18, 98], ⟨128, true, (87877/250000)⟩⟩, ⟨.polynomial 39, [27, 112, 98], ⟨129, true, (321303/1000000)⟩⟩, ⟨.polynomial 87, [59, 20, 53], ⟨278, true, (19961/62500)⟩⟩, ⟨.polynomial 88, [58, 27, 57], ⟨349, false, (193761/250000)⟩⟩]
def state17 : List Endpoint := [⟨349, false, (193761/250000)⟩, ⟨278, true, (19961/62500)⟩, ⟨129, true, (321303/1000000)⟩, ⟨128, true, (87877/250000)⟩, ⟨125, true, (392527/1000000)⟩, ⟨249, true, (391483/1000000)⟩, ⟨18, true, (34921/100000)⟩, ⟨58, true, (418509/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨349, false, (193761/250000)⟩, ⟨278, true, (19961/62500)⟩, ⟨129, true, (321303/1000000)⟩, ⟨128, true, (87877/250000)⟩, ⟨125, true, (392527/1000000)⟩, ⟨249, true, (391483/1000000)⟩, ⟨18, true, (34921/100000)⟩, ⟨58, true, (418509/1000000)⟩, ⟨49, true, (108367/250000)⟩, ⟨39, true, (529607/1000000)⟩, ⟨34, true, (160847/500000)⟩, ⟨29, true, (364173/1000000)⟩, ⟨568, true, (75813/500000)⟩, ⟨178, true, (15019/125000)⟩, ⟨47, true, (210259/1000000)⟩, ⟨257, true, (2566/15625)⟩, ⟨27, true, (178173/1000000)⟩, ⟨16, true, (16321/100000)⟩, ⟨136, true, (121437/1000000)⟩, ⟨36, true, (67847/500000)⟩, ⟨268, true, (12373/125000)⟩, ⟨589, true, (28363/250000)⟩, ⟨789, true, (46207/250000)⟩, ⟨479, true, (130209/1000000)⟩, ⟨489, true, (27331/250000)⟩, ⟨127, true, (135303/1000000)⟩, ⟨239, true, (150923/1000000)⟩, ⟨123, true, (20703/200000)⟩, ⟨28, true, (125103/1000000)⟩, ⟨145, true, (174577/500000)⟩, ⟨378, true, (1977/6250)⟩, ⟨349, true, (174793/500000)⟩, ⟨347, true, (313543/1000000)⟩, ⟨245, true, (325181/1000000)⟩, ⟨69, true, (343871/1000000)⟩, ⟨24, true, (329031/1000000)⟩, ⟨678, true, (101609/1000000)⟩, ⟨78, true, (8861/25000)⟩, ⟨67, true, (29769/200000)⟩, ⟨267, true, (118783/1000000)⟩, ⟨467, true, (30959/250000)⟩, ⟨378, false, (115169/200000)⟩, ⟨169, false, (9819/20000)⟩, ⟨236, true, (94613/1000000)⟩, ⟨167, true, (100733/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨78, false, (560337/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 27, 29, 30, 33, 34, 35, 39, 40, 41, 42, 47, 48, 53, 55, 56, 57, 61, 63, 64, 69, 70, 71, 73, 74, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [73, 23, 68], ⟨149, true, (316209/1000000)⟩⟩, ⟨.polynomial 89, [14, 69, 23], ⟨189, true, (19899/50000)⟩⟩, ⟨.polynomial 47, [36, 69], ⟨269, true, (159107/1000000)⟩⟩, ⟨.polynomial 48, [33, 49], ⟨38, true, (143059/1000000)⟩⟩, ⟨.polynomial 49, [6, 46], ⟨126, true, (33421/200000)⟩⟩, ⟨.polynomial 51, [34], ⟨134, false, (325423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [73, 88, 94, 22, 34, 66], ⟨78, false, (557673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [74, 89, 95, 23, 26, 50, 83], ⟨367, true, (6281/62500)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (6281/62500)⟩, ⟨78, false, (557673/1000000)⟩, ⟨134, false, (325423/500000)⟩, ⟨126, true, (33421/200000)⟩, ⟨38, true, (143059/1000000)⟩, ⟨269, true, (159107/1000000)⟩, ⟨189, true, (19899/50000)⟩, ⟨149, true, (316209/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [75, 90, 96, 24, 17, 34], ⟨379, true, (115141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [76, 91, 97, 25, 104, 57, 33], ⟨478, true, (5293/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [77, 92, 98, 26, 18, 15], ⟨479, true, (139577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [72, 80, 100, 28, 19, 10, 35], ⟨469, true, (17519/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [5, 48, 101, 50, 99, 34], ⟨689, true, (15727/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 0, 47, 102, 112, 99, 39], ⟨236, true, (99157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [74, 36, 102, 51, 113, 100, 40], ⟨237, true, (23293/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [60, 55, 54, 99, 101, 93, 45], ⟨368, true, (123021/1000000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (123021/1000000)⟩, ⟨237, true, (23293/200000)⟩, ⟨236, true, (99157/1000000)⟩, ⟨689, true, (15727/100000)⟩, ⟨469, true, (17519/100000)⟩, ⟨479, true, (139577/1000000)⟩, ⟨478, true, (5293/40000)⟩, ⟨379, true, (115141/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [75, 28, 36, 99, 98, 86, 38], ⟨679, true, (2067/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [75, 86, 37, 12, 50, 46, 92], ⟨456, true, (74637/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [75, 86, 100, 43, 51, 47, 92], ⟨457, true, (35139/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [19, 7, 95, 98, 118, 54, 30], ⟨26, true, (153861/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [73, 89, 4, 38, 52, 93, 10], ⟨467, true, (64823/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [74, 90, 5, 39, 52, 20, 45], ⟨469, true, (5581/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [63, 58, 6, 14, 69, 113, 28], ⟨16, true, (170533/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [75, 10, 99, 7, 50, 26, 25], ⟨126, true, (175769/1000000)⟩⟩]
def state20 : List Endpoint := [⟨126, true, (175769/1000000)⟩, ⟨16, true, (170533/1000000)⟩, ⟨469, true, (5581/31250)⟩, ⟨467, true, (64823/500000)⟩, ⟨26, true, (153861/1000000)⟩, ⟨457, true, (35139/200000)⟩, ⟨456, true, (74637/500000)⟩, ⟨679, true, (2067/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨126, true, (175769/1000000)⟩, ⟨16, true, (170533/1000000)⟩, ⟨469, true, (5581/31250)⟩, ⟨467, true, (64823/500000)⟩, ⟨26, true, (153861/1000000)⟩, ⟨457, true, (35139/200000)⟩, ⟨456, true, (74637/500000)⟩, ⟨679, true, (2067/20000)⟩, ⟨368, true, (123021/1000000)⟩, ⟨237, true, (23293/200000)⟩, ⟨236, true, (99157/1000000)⟩, ⟨689, true, (15727/100000)⟩, ⟨479, true, (139577/1000000)⟩, ⟨478, true, (5293/40000)⟩, ⟨379, true, (115141/1000000)⟩, ⟨367, true, (6281/62500)⟩, ⟨78, false, (557673/1000000)⟩, ⟨134, false, (325423/500000)⟩, ⟨38, true, (143059/1000000)⟩, ⟨269, true, (159107/1000000)⟩, ⟨189, true, (19899/50000)⟩, ⟨278, true, (19961/62500)⟩, ⟨125, true, (392527/1000000)⟩, ⟨18, true, (34921/100000)⟩, ⟨58, true, (418509/1000000)⟩, ⟨39, true, (529607/1000000)⟩, ⟨34, true, (160847/500000)⟩, ⟨29, true, (364173/1000000)⟩, ⟨47, true, (210259/1000000)⟩, ⟨257, true, (2566/15625)⟩, ⟨136, true, (121437/1000000)⟩, ⟨268, true, (12373/125000)⟩, ⟨589, true, (28363/250000)⟩, ⟨69, true, (343871/1000000)⟩, ⟨24, true, (329031/1000000)⟩, ⟨378, false, (115169/200000)⟩, ⟨167, true, (100733/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 28, 30, 31, 33, 34, 35, 38, 39, 42, 44, 45, 58, 59, 65, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [43, 11, 66, 8, 9, 21, 72], ⟨267, true, (128859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 62, 64, 6, 76, 23], ⟨127, true, (6899/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 63, 65, 7, 48, 19], ⟨347, false, (257243/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [44, 61, 15, 66, 37, 91, 30], ⟨27, true, (7151/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 62, 16, 67, 30, 42, 29], ⟨37, true, (328601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 63, 17, 68, 91, 6, 38], ⟨67, true, (4847/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [47, 64, 18, 69, 91, 29, 83], ⟨78, true, (183501/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [48, 65, 19, 70, 69, 66, 18], ⟨678, true, (25967/250000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (25967/250000)⟩, ⟨78, true, (183501/500000)⟩, ⟨67, true, (4847/31250)⟩, ⟨37, true, (328601/1000000)⟩, ⟨27, true, (7151/40000)⟩, ⟨347, false, (257243/500000)⟩, ⟨127, true, (6899/50000)⟩, ⟨267, true, (128859/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [12, 94, 82], ⟨24, true, (339861/1000000)⟩⟩, ⟨.polynomial 54, [5, 87, 81], ⟨29, true, (14591/40000)⟩⟩, ⟨.polynomial 0, [5, 88, 24], ⟨39, true, (268371/500000)⟩⟩, ⟨.polynomial 55, [39, 89, 23], ⟨49, true, (110709/250000)⟩⟩, ⟨.polynomial 56, [13, 91, 71], ⟨18, true, (356533/1000000)⟩⟩, ⟨.polynomial 57, [7, 91, 20], ⟨69, true, (175727/500000)⟩⟩, ⟨.polynomial 58, [88, 87, 20], ⟨245, true, (167637/500000)⟩⟩, ⟨.polynomial 59, [89, 34, 17], ⟨249, true, (430699/1000000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (430699/1000000)⟩, ⟨245, true, (167637/500000)⟩, ⟨69, true, (175727/500000)⟩, ⟨18, true, (356533/1000000)⟩, ⟨49, true, (110709/250000)⟩, ⟨39, true, (268371/500000)⟩, ⟨29, true, (14591/40000)⟩, ⟨24, true, (339861/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [45, 14, 77], ⟨125, true, (98801/250000)⟩⟩, ⟨.polynomial 61, [17, 48, 76], ⟨128, true, (367753/1000000)⟩⟩, ⟨.polynomial 62, [16, 90, 76], ⟨129, true, (16199/50000)⟩⟩, ⟨.polynomial 90, [18, 50, 11], ⟨278, true, (331711/1000000)⟩⟩, ⟨.polynomial 63, [89, 35, 23], ⟨347, true, (161571/500000)⟩⟩, ⟨.polynomial 64, [90, 87, 23], ⟨349, true, (22787/62500)⟩⟩, ⟨.polynomial 65, [52, 30, 81], ⟨138, true, (168729/500000)⟩⟩, ⟨.polynomial 91, [63, 37, 81], ⟨139, true, (365863/1000000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (365863/1000000)⟩, ⟨138, true, (168729/500000)⟩, ⟨349, true, (22787/62500)⟩, ⟨347, true, (161571/500000)⟩, ⟨278, true, (331711/1000000)⟩, ⟨129, true, (16199/50000)⟩, ⟨128, true, (367753/1000000)⟩, ⟨125, true, (98801/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [39, 32, 16], ⟨378, true, (65477/200000)⟩⟩, ⟨.polynomial 67, [33, 91, 36], ⟨389, true, (373291/1000000)⟩⟩, ⟨.polynomial 68, [31, 89, 87], ⟨145, true, (72339/200000)⟩⟩, ⟨.polynomial 69, [90, 39, 85], ⟨149, true, (325577/1000000)⟩⟩, ⟨.polynomial 70, [64, 86, 35], ⟨169, true, (297083/1000000)⟩⟩, ⟨.polynomial 2, [118, 106, 19, 47, 84], ⟨28, true, (7053/50000)⟩⟩, ⟨.polynomial 72, [119, 7, 68, 106, 86], ⟨123, true, (53443/500000)⟩⟩, ⟨.polynomial 73, [120, 5, 20, 107, 87], ⟨239, true, (39447/250000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (39447/250000)⟩, ⟨123, true, (53443/500000)⟩, ⟨28, true, (7053/50000)⟩, ⟨169, true, (297083/1000000)⟩, ⟨149, true, (325577/1000000)⟩, ⟨145, true, (72339/200000)⟩, ⟨389, true, (373291/1000000)⟩, ⟨378, true, (65477/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 74, [119, 5, 116, 103, 77], ⟨45, true, (52811/200000)⟩⟩, ⟨.polynomial 75, [71, 6, 117, 103, 78], ⟨14, true, (255339/1000000)⟩⟩, ⟨.polynomial 6, [109, 95, 17, 97, 76], ⟨127, true, (138419/1000000)⟩⟩, ⟨.polynomial 8, [120, 67, 112, 100, 87], ⟨489, true, (2199/20000)⟩⟩, ⟨.polynomial 76, [25, 108, 114, 4, 93], ⟨379, true, (11751/100000)⟩⟩, ⟨.polynomial 77, [25, 109, 115, 21, 94], ⟨479, true, (147797/1000000)⟩⟩, ⟨.polynomial 13, [120, 2, 115, 102, 92], ⟨589, true, (5683/50000)⟩⟩, ⟨.polynomial 92, [10, 57, 105, 26, 15, 118, 90], ⟨136, true, (125367/1000000)⟩⟩]
def state25 : List Endpoint := [⟨136, true, (125367/1000000)⟩, ⟨589, true, (5683/50000)⟩, ⟨479, true, (147797/1000000)⟩, ⟨379, true, (11751/100000)⟩, ⟨489, true, (2199/20000)⟩, ⟨127, true, (138419/1000000)⟩, ⟨14, true, (255339/1000000)⟩, ⟨45, true, (52811/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨136, true, (125367/1000000)⟩, ⟨589, true, (5683/50000)⟩, ⟨479, true, (147797/1000000)⟩, ⟨379, true, (11751/100000)⟩, ⟨489, true, (2199/20000)⟩, ⟨127, true, (138419/1000000)⟩, ⟨14, true, (255339/1000000)⟩, ⟨45, true, (52811/200000)⟩, ⟨239, true, (39447/250000)⟩, ⟨123, true, (53443/500000)⟩, ⟨28, true, (7053/50000)⟩, ⟨149, true, (325577/1000000)⟩, ⟨145, true, (72339/200000)⟩, ⟨378, true, (65477/200000)⟩, ⟨139, true, (365863/1000000)⟩, ⟨349, true, (22787/62500)⟩, ⟨347, true, (161571/500000)⟩, ⟨278, true, (331711/1000000)⟩, ⟨129, true, (16199/50000)⟩, ⟨128, true, (367753/1000000)⟩, ⟨249, true, (430699/1000000)⟩, ⟨245, true, (167637/500000)⟩, ⟨69, true, (175727/500000)⟩, ⟨18, true, (356533/1000000)⟩, ⟨29, true, (14591/40000)⟩, ⟨24, true, (339861/1000000)⟩, ⟨678, true, (25967/250000)⟩, ⟨78, true, (183501/500000)⟩, ⟨37, true, (328601/1000000)⟩, ⟨27, true, (7151/40000)⟩, ⟨347, false, (257243/500000)⟩, ⟨267, true, (128859/1000000)⟩, ⟨126, true, (175769/1000000)⟩, ⟨467, true, (64823/500000)⟩, ⟨457, true, (35139/200000)⟩, ⟨456, true, (74637/500000)⟩, ⟨368, true, (123021/1000000)⟩, ⟨236, true, (99157/1000000)⟩, ⟨478, true, (5293/40000)⟩, ⟨78, false, (557673/1000000)⟩, ⟨134, false, (325423/500000)⟩, ⟨269, true, (159107/1000000)⟩, ⟨189, true, (19899/50000)⟩, ⟨58, true, (418509/1000000)⟩, ⟨378, false, (115169/200000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 33, 35, 36, 37, 39, 40, 43, 45, 46, 48, 50, 53, 56, 57, 59, 60, 64, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [38, 37, 13, 82, 76, 31, 30], ⟨268, true, (4319/40000)⟩⟩, ⟨.polynomial 93, [44, 81, 2, 30, 91, 18, 60], ⟨257, true, (173493/1000000)⟩⟩, ⟨.polynomial 80, [9, 2, 37, 48, 96, 77, 42], ⟨56, true, (95359/500000)⟩⟩, ⟨.polynomial 17, [13, 77, 88, 40, 27, 39, 58], ⟨36, true, (72381/500000)⟩⟩, ⟨.polynomial 81, [23, 78, 46, 41, 22, 40, 59], ⟨136, true, (16199/125000)⟩⟩, ⟨.polynomial 19, [85, 11, 91, 88, 29, 76, 54], ⟨27, true, (18097/100000)⟩⟩, ⟨.polynomial 22, [101, 77, 98, 22, 52, 40, 59], ⟨47, true, (10869/50000)⟩⟩, ⟨.polynomial 26, [100, 73, 11, 96, 92, 78, 69], ⟨178, true, (120221/1000000)⟩⟩]
def state26 : List Endpoint := [⟨178, true, (120221/1000000)⟩, ⟨47, true, (10869/50000)⟩, ⟨27, true, (18097/100000)⟩, ⟨136, true, (16199/125000)⟩, ⟨36, true, (72381/500000)⟩, ⟨56, true, (95359/500000)⟩, ⟨257, true, (173493/1000000)⟩, ⟨268, true, (4319/40000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [87, 75, 20, 44, 83, 78, 48], ⟨568, true, (81591/500000)⟩⟩, ⟨.polynomial 94, [20, 45, 23, 79, 24, 76, 49], ⟨689, true, (33183/200000)⟩⟩, ⟨.polynomial 31, [4, 96, 90], ⟨29, true, (36697/100000)⟩⟩, ⟨.polynomial 32, [7, 105, 88], ⟨34, true, (165381/500000)⟩⟩, ⟨.polynomial 83, [40, 98, 15], ⟨39, true, (539111/1000000)⟩⟩, ⟨.polynomial 33, [6, 99, 15], ⟨49, true, (458177/1000000)⟩⟩, ⟨.polynomial 84, [11, 101, 5], ⟨58, true, (4469/10000)⟩⟩, ⟨.polynomial 38, [13, 20, 84], ⟨125, true, (25307/62500)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (25307/62500)⟩, ⟨58, true, (4469/10000)⟩, ⟨49, true, (458177/1000000)⟩, ⟨39, true, (539111/1000000)⟩, ⟨34, true, (165381/500000)⟩, ⟨29, true, (36697/100000)⟩, ⟨689, true, (33183/200000)⟩, ⟨568, true, (81591/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 86, [48, 15, 83], ⟨128, true, (47093/125000)⟩⟩, ⟨.polynomial 39, [22, 97, 83], ⟨129, true, (324419/1000000)⟩⟩, ⟨.polynomial 87, [49, 17, 44], ⟨278, true, (170351/500000)⟩⟩, ⟨.polynomial 40, [18, 60, 9], ⟨289, true, (432997/1000000)⟩⟩, ⟨.polynomial 44, [91, 22, 86], ⟨149, true, (333797/1000000)⟩⟩, ⟨.polynomial 47, [43, 86], ⟨269, true, (32523/200000)⟩⟩, ⟨.polynomial 48, [35, 61], ⟨38, true, (37229/250000)⟩⟩, ⟨.polynomial 51, [35], ⟨134, false, (127661/200000)⟩⟩]
def state28 : List Endpoint := [⟨134, false, (127661/200000)⟩, ⟨38, true, (37229/250000)⟩, ⟨269, true, (32523/200000)⟩, ⟨149, true, (333797/1000000)⟩, ⟨289, true, (432997/1000000)⟩, ⟨278, true, (170351/500000)⟩, ⟨129, true, (324419/1000000)⟩, ⟨128, true, (47093/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [89, 104, 110, 18, 34, 83], ⟨78, false, (554973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [90, 105, 111, 19, 21, 62, 99], ⟨367, true, (102799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [91, 106, 112, 20, 13, 34], ⟨379, true, (117911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [92, 107, 113, 21, 120, 74, 31], ⟨478, true, (132589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [93, 108, 114, 22, 14, 48], ⟨479, true, (18799/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [94, 109, 115, 23, 114, 9], ⟨789, true, (190681/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [91, 99, 119, 121, 55, 51, 113], ⟨247, true, (70467/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [90, 21, 53, 118, 128, 115, 39], ⟨236, true, (49943/500000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (49943/500000)⟩, ⟨247, true, (70467/200000)⟩, ⟨789, true, (190681/1000000)⟩, ⟨479, true, (18799/125000)⟩, ⟨478, true, (132589/1000000)⟩, ⟨379, true, (117911/1000000)⟩, ⟨367, true, (102799/1000000)⟩, ⟨78, false, (554973/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [91, 2, 118, 59, 129, 116, 40], ⟨237, true, (120177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [78, 66, 64, 115, 117, 109, 46], ⟨368, true, (31127/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [92, 25, 33, 115, 114, 102, 4], ⟨679, true, (10401/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [92, 102, 34, 67, 56, 47, 108], ⟨456, true, (154783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [93, 103, 35, 68, 5, 107, 8], ⟨467, true, (521/4000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [93, 103, 117, 42, 58, 49, 109], ⟨457, true, (22441/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [68, 1, 12, 115, 135, 63, 32], ⟨26, true, (79113/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [91, 106, 5, 34, 55, 110, 11], ⟨467, true, (65727/500000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (65727/500000)⟩, ⟨26, true, (79113/500000)⟩, ⟨457, true, (22441/125000)⟩, ⟨467, true, (521/4000)⟩, ⟨456, true, (154783/1000000)⟩, ⟨679, true, (10401/100000)⟩, ⟨368, true, (31127/250000)⟩, ⟨237, true, (120177/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨467, true, (65727/500000)⟩, ⟨26, true, (79113/500000)⟩, ⟨457, true, (22441/125000)⟩, ⟨456, true, (154783/1000000)⟩, ⟨679, true, (10401/100000)⟩, ⟨368, true, (31127/250000)⟩, ⟨237, true, (120177/1000000)⟩, ⟨236, true, (49943/500000)⟩, ⟨789, true, (190681/1000000)⟩, ⟨479, true, (18799/125000)⟩, ⟨478, true, (132589/1000000)⟩, ⟨379, true, (117911/1000000)⟩, ⟨367, true, (102799/1000000)⟩, ⟨78, false, (554973/1000000)⟩, ⟨134, false, (127661/200000)⟩, ⟨38, true, (37229/250000)⟩, ⟨269, true, (32523/200000)⟩, ⟨149, true, (333797/1000000)⟩, ⟨278, true, (170351/500000)⟩, ⟨129, true, (324419/1000000)⟩, ⟨128, true, (47093/125000)⟩, ⟨125, true, (25307/62500)⟩, ⟨58, true, (4469/10000)⟩, ⟨39, true, (539111/1000000)⟩, ⟨34, true, (165381/500000)⟩, ⟨29, true, (36697/100000)⟩, ⟨689, true, (33183/200000)⟩, ⟨178, true, (120221/1000000)⟩, ⟨47, true, (10869/50000)⟩, ⟨136, true, (16199/125000)⟩, ⟨257, true, (173493/1000000)⟩, ⟨268, true, (4319/40000)⟩, ⟨589, true, (5683/50000)⟩, ⟨489, true, (2199/20000)⟩, ⟨123, true, (53443/500000)⟩, ⟨349, true, (22787/62500)⟩, ⟨69, true, (175727/500000)⟩, ⟨18, true, (356533/1000000)⟩, ⟨24, true, (339861/1000000)⟩, ⟨678, true, (25967/250000)⟩, ⟨378, false, (115169/200000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 35, 38, 39, 41, 44, 49, 55, 62, 63, 65, 66, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [48, 62, 5, 29, 35, 17, 33], ⟨469, true, (184663/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [41, 40, 6, 13, 43, 85, 38], ⟨16, true, (34719/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [49, 28, 71, 7, 36, 22, 21], ⟨126, true, (182511/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [50, 29, 72, 8, 9, 21, 78], ⟨267, true, (3323/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [50, 68, 70, 6, 82, 25], ⟨127, true, (140009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 69, 71, 7, 55, 19], ⟨347, false, (506053/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [51, 67, 15, 72, 44, 96, 31], ⟨27, true, (181079/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [52, 68, 16, 73, 31, 49, 30], ⟨37, true, (165871/500000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (165871/500000)⟩, ⟨27, true, (181079/1000000)⟩, ⟨347, false, (506053/1000000)⟩, ⟨127, true, (140009/1000000)⟩, ⟨267, true, (3323/25000)⟩, ⟨126, true, (182511/1000000)⟩, ⟨16, true, (34719/200000)⟩, ⟨469, true, (184663/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 69, 17, 74, 96, 6, 44], ⟨67, true, (39687/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 70, 18, 75, 96, 46, 89], ⟨78, true, (74077/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 71, 19, 76, 75, 72, 36], ⟨678, true, (10533/100000)⟩⟩, ⟨.polynomial 53, [12, 99, 88], ⟨24, true, (172113/500000)⟩⟩, ⟨.polynomial 54, [5, 93, 87], ⟨29, true, (367079/1000000)⟩⟩, ⟨.polynomial 0, [5, 94, 24], ⟨39, true, (542653/1000000)⟩⟩, ⟨.polynomial 55, [42, 95, 23], ⟨49, true, (115193/250000)⟩⟩, ⟨.polynomial 56, [13, 97, 77], ⟨18, true, (71919/200000)⟩⟩]
def state32 : List Endpoint := [⟨18, true, (71919/200000)⟩, ⟨49, true, (115193/250000)⟩, ⟨39, true, (542653/1000000)⟩, ⟨29, true, (367079/1000000)⟩, ⟨24, true, (172113/500000)⟩, ⟨678, true, (10533/100000)⟩, ⟨78, true, (74077/200000)⟩, ⟨67, true, (39687/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [7, 97, 20], ⟨69, true, (177879/500000)⟩⟩, ⟨.polynomial 58, [94, 93, 20], ⟨245, true, (340783/1000000)⟩⟩, ⟨.polynomial 59, [95, 34, 17], ⟨249, true, (220139/500000)⟩⟩, ⟨.polynomial 60, [49, 14, 83], ⟨125, true, (203251/500000)⟩⟩, ⟨.polynomial 61, [17, 51, 82], ⟨128, true, (191743/500000)⟩⟩, ⟨.polynomial 62, [16, 96, 82], ⟨129, true, (326009/1000000)⟩⟩, ⟨.polynomial 90, [18, 53, 11], ⟨278, true, (13849/40000)⟩⟩, ⟨.polynomial 63, [95, 35, 23], ⟨347, true, (327253/1000000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (327253/1000000)⟩, ⟨278, true, (13849/40000)⟩, ⟨129, true, (326009/1000000)⟩, ⟨128, true, (191743/500000)⟩, ⟨125, true, (203251/500000)⟩, ⟨249, true, (220139/500000)⟩, ⟨245, true, (340783/1000000)⟩, ⟨69, true, (177879/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [96, 93, 23], ⟨349, true, (370663/1000000)⟩⟩, ⟨.polynomial 65, [54, 30, 87], ⟨138, true, (3471/10000)⟩⟩, ⟨.polynomial 91, [70, 37, 87], ⟨139, true, (368633/1000000)⟩⟩, ⟨.polynomial 66, [39, 32, 16], ⟨378, true, (332637/1000000)⟩⟩, ⟨.polynomial 67, [33, 97, 54], ⟨389, true, (383423/1000000)⟩⟩, ⟨.polynomial 68, [31, 95, 93], ⟨145, true, (45691/125000)⟩⟩, ⟨.polynomial 69, [96, 39, 91], ⟨149, true, (42049/125000)⟩⟩, ⟨.polynomial 71, [58, 92, 39], ⟨189, true, (201951/500000)⟩⟩]
def state34 : List Endpoint := [⟨189, true, (201951/500000)⟩, ⟨149, true, (42049/125000)⟩, ⟨145, true, (45691/125000)⟩, ⟨389, true, (383423/1000000)⟩, ⟨378, true, (332637/1000000)⟩, ⟨139, true, (368633/1000000)⟩, ⟨138, true, (3471/10000)⟩, ⟨349, true, (370663/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨189, true, (201951/500000)⟩, ⟨149, true, (42049/125000)⟩, ⟨145, true, (45691/125000)⟩, ⟨389, true, (383423/1000000)⟩, ⟨378, true, (332637/1000000)⟩, ⟨139, true, (368633/1000000)⟩, ⟨138, true, (3471/10000)⟩, ⟨349, true, (370663/1000000)⟩, ⟨347, true, (327253/1000000)⟩, ⟨278, true, (13849/40000)⟩, ⟨129, true, (326009/1000000)⟩, ⟨128, true, (191743/500000)⟩, ⟨125, true, (203251/500000)⟩, ⟨249, true, (220139/500000)⟩, ⟨245, true, (340783/1000000)⟩, ⟨69, true, (177879/500000)⟩, ⟨18, true, (71919/200000)⟩, ⟨49, true, (115193/250000)⟩, ⟨39, true, (542653/1000000)⟩, ⟨29, true, (367079/1000000)⟩, ⟨24, true, (172113/500000)⟩, ⟨678, true, (10533/100000)⟩, ⟨78, true, (74077/200000)⟩, ⟨37, true, (165871/500000)⟩, ⟨27, true, (181079/1000000)⟩, ⟨347, false, (506053/1000000)⟩, ⟨267, true, (3323/25000)⟩, ⟨126, true, (182511/1000000)⟩, ⟨467, true, (65727/500000)⟩, ⟨457, true, (22441/125000)⟩, ⟨456, true, (154783/1000000)⟩, ⟨368, true, (31127/250000)⟩, ⟨236, true, (49943/500000)⟩, ⟨478, true, (132589/1000000)⟩, ⟨78, false, (554973/1000000)⟩, ⟨134, false, (127661/200000)⟩, ⟨38, true, (37229/250000)⟩, ⟨269, true, (32523/200000)⟩, ⟨58, true, (4469/10000)⟩, ⟨136, true, (16199/125000)⟩, ⟨589, true, (5683/50000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 34, 35, 37, 39, 42, 45, 46, 47, 48, 54, 61, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [91, 80, 19, 36, 58], ⟨28, true, (144057/1000000)⟩⟩, ⟨.polynomial 72, [92, 7, 43, 80, 60], ⟨123, true, (108557/1000000)⟩⟩, ⟨.polynomial 73, [93, 5, 20, 81, 61], ⟨239, true, (160569/1000000)⟩⟩, ⟨.polynomial 74, [92, 5, 89, 77, 52], ⟨45, true, (266401/1000000)⟩⟩, ⟨.polynomial 75, [46, 6, 90, 77, 53], ⟨14, true, (64143/250000)⟩⟩, ⟨.polynomial 6, [83, 69, 17, 71, 51], ⟨127, true, (140269/1000000)⟩⟩, ⟨.polynomial 8, [93, 46, 86, 74, 62], ⟨489, true, (110017/1000000)⟩⟩, ⟨.polynomial 76, [25, 82, 88, 4, 67], ⟨379, true, (118981/1000000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (118981/1000000)⟩, ⟨489, true, (110017/1000000)⟩, ⟨127, true, (140269/1000000)⟩, ⟨14, true, (64143/250000)⟩, ⟨45, true, (266401/1000000)⟩, ⟨239, true, (160569/1000000)⟩, ⟨123, true, (108557/1000000)⟩, ⟨28, true, (144057/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 77, [25, 83, 89, 21, 68], ⟨479, true, (38113/250000)⟩⟩, ⟨.polynomial 13, [94, 2, 89, 76, 66], ⟨589, true, (113683/1000000)⟩⟩, ⟨.polynomial 79, [43, 42, 14, 87, 81, 36, 35], ⟨268, true, (6983/62500)⟩⟩, ⟨.polynomial 93, [49, 86, 1, 35, 96, 20, 66], ⟨257, true, (181443/1000000)⟩⟩, ⟨.polynomial 80, [8, 51, 42, 54, 100, 82, 47], ⟨56, true, (99549/500000)⟩⟩, ⟨.polynomial 17, [12, 82, 93, 45, 32, 44, 64], ⟨36, true, (29321/200000)⟩⟩, ⟨.polynomial 81, [25, 83, 14, 46, 24, 45, 65], ⟨136, true, (133107/1000000)⟩⟩, ⟨.polynomial 19, [90, 10, 96, 93, 34, 81, 60], ⟨27, true, (2837/15625)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (2837/15625)⟩, ⟨136, true, (133107/1000000)⟩, ⟨36, true, (29321/200000)⟩, ⟨56, true, (99549/500000)⟩, ⟨257, true, (181443/1000000)⟩, ⟨268, true, (6983/62500)⟩, ⟨589, true, (113683/1000000)⟩, ⟨479, true, (38113/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [105, 82, 102, 24, 58, 45, 65], ⟨47, true, (43987/200000)⟩⟩, ⟨.polynomial 26, [104, 78, 10, 101, 97, 83, 74], ⟨178, true, (120229/1000000)⟩⟩, ⟨.polynomial 28, [92, 80, 20, 49, 88, 83, 53], ⟨568, true, (83989/500000)⟩⟩, ⟨.polynomial 94, [20, 50, 24, 84, 26, 81, 54], ⟨689, true, (17333/100000)⟩⟩, ⟨.polynomial 31, [4, 101, 95], ⟨29, true, (22973/62500)⟩⟩, ⟨.polynomial 32, [7, 109, 93], ⟨34, true, (66521/200000)⟩⟩, ⟨.polynomial 83, [45, 103, 14], ⟨39, true, (543723/1000000)⟩⟩, ⟨.polynomial 33, [6, 104, 14], ⟨49, true, (465387/1000000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (465387/1000000)⟩, ⟨39, true, (543723/1000000)⟩, ⟨34, true, (66521/200000)⟩, ⟨29, true, (22973/62500)⟩, ⟨689, true, (17333/100000)⟩, ⟨568, true, (83989/500000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨47, true, (43987/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [11, 106, 5], ⟨58, true, (115019/250000)⟩⟩, ⟨.polynomial 38, [13, 19, 89], ⟨125, true, (51839/125000)⟩⟩, ⟨.polynomial 86, [53, 15, 88], ⟨128, true, (387239/1000000)⟩⟩, ⟨.polynomial 39, [21, 102, 88], ⟨129, true, (326269/1000000)⟩⟩, ⟨.polynomial 87, [54, 17, 49], ⟨278, true, (174989/500000)⟩⟩, ⟨.polynomial 40, [18, 66, 9], ⟨289, true, (447673/1000000)⟩⟩, ⟨.polynomial 44, [96, 21, 91], ⟨149, true, (84613/250000)⟩⟩, ⟨.polynomial 47, [46, 91], ⟨269, true, (164607/1000000)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (164607/1000000)⟩, ⟨149, true, (84613/250000)⟩, ⟨289, true, (447673/1000000)⟩, ⟨278, true, (174989/500000)⟩, ⟨129, true, (326269/1000000)⟩, ⟨128, true, (387239/1000000)⟩, ⟨125, true, (51839/125000)⟩, ⟨58, true, (115019/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨269, true, (164607/1000000)⟩, ⟨149, true, (84613/250000)⟩, ⟨289, true, (447673/1000000)⟩, ⟨278, true, (174989/500000)⟩, ⟨129, true, (326269/1000000)⟩, ⟨128, true, (387239/1000000)⟩, ⟨125, true, (51839/125000)⟩, ⟨58, true, (115019/250000)⟩, ⟨49, true, (465387/1000000)⟩, ⟨39, true, (543723/1000000)⟩, ⟨34, true, (66521/200000)⟩, ⟨29, true, (22973/62500)⟩, ⟨689, true, (17333/100000)⟩, ⟨568, true, (83989/500000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨47, true, (43987/200000)⟩, ⟨27, true, (2837/15625)⟩, ⟨136, true, (133107/1000000)⟩, ⟨36, true, (29321/200000)⟩, ⟨257, true, (181443/1000000)⟩, ⟨268, true, (6983/62500)⟩, ⟨589, true, (113683/1000000)⟩, ⟨489, true, (110017/1000000)⟩, ⟨127, true, (140269/1000000)⟩, ⟨239, true, (160569/1000000)⟩, ⟨123, true, (108557/1000000)⟩, ⟨28, true, (144057/1000000)⟩, ⟨145, true, (45691/125000)⟩, ⟨378, true, (332637/1000000)⟩, ⟨349, true, (370663/1000000)⟩, ⟨347, true, (327253/1000000)⟩, ⟨249, true, (220139/500000)⟩, ⟨245, true, (340783/1000000)⟩, ⟨69, true, (177879/500000)⟩, ⟨18, true, (71919/200000)⟩, ⟨24, true, (172113/500000)⟩, ⟨78, true, (74077/200000)⟩, ⟨347, false, (506053/1000000)⟩, ⟨267, true, (3323/25000)⟩, ⟨126, true, (182511/1000000)⟩, ⟨467, true, (65727/500000)⟩, ⟨236, true, (49943/500000)⟩, ⟨78, false, (554973/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 29, 30, 31, 34, 36, 39, 40, 45, 46, 47, 48, 52, 54, 57, 58, 59, 60, 64, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [28, 42], ⟨38, true, (76091/500000)⟩⟩, ⟨.polynomial 51, [28], ⟨134, false, (79309/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [64, 78, 84, 18, 28, 59], ⟨78, false, (277233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [65, 79, 85, 19, 21, 44, 74], ⟨367, true, (51617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [66, 80, 86, 20, 13, 28], ⟨379, true, (59581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [67, 81, 87, 21, 92, 50, 27], ⟨478, true, (8289/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [68, 82, 88, 22, 14, 37], ⟨479, true, (153233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [69, 83, 89, 23, 88, 9], ⟨789, true, (48291/250000)⟩⟩]
def state39 : List Endpoint := [⟨789, true, (48291/250000)⟩, ⟨479, true, (153233/1000000)⟩, ⟨478, true, (8289/62500)⟩, ⟨379, true, (59581/500000)⟩, ⟨367, true, (51617/500000)⟩, ⟨78, false, (277233/500000)⟩, ⟨134, false, (79309/125000)⟩, ⟨38, true, (76091/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 20, 41, 91, 99, 88, 32], ⟨236, true, (50091/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 1, 91, 45, 100, 89, 33], ⟨237, true, (24321/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [53, 50, 48, 88, 90, 83, 38], ⟨368, true, (62607/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [67, 24, 31, 88, 87, 76, 3], ⟨679, true, (10429/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [67, 76, 32, 51, 44, 39, 82], ⟨456, true, (157119/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [67, 76, 89, 36, 45, 40, 82], ⟨457, true, (18111/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [51, 54, 10, 88, 105, 49, 30], ⟨26, true, (80263/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [65, 79, 4, 32, 45, 83, 9], ⟨467, true, (132217/1000000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (132217/1000000)⟩, ⟨26, true, (80263/500000)⟩, ⟨457, true, (18111/100000)⟩, ⟨456, true, (157119/1000000)⟩, ⟨679, true, (10429/100000)⟩, ⟨368, true, (62607/500000)⟩, ⟨237, true, (24321/200000)⟩, ⟨236, true, (50091/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [66, 80, 5, 33, 45, 17, 38], ⟨469, true, (186601/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [66, 29, 88, 6, 61, 51, 101], ⟨16, true, (21957/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [67, 30, 89, 7, 43, 23, 22], ⟨126, true, (92813/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [68, 31, 90, 8, 9, 22, 95], ⟨267, true, (134821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [68, 86, 88, 6, 99, 26], ⟨127, true, (141613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [69, 87, 89, 7, 73, 19], ⟨347, false, (20139/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [69, 85, 15, 90, 57, 112, 33], ⟨27, true, (90959/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [70, 86, 16, 91, 33, 67, 32], ⟨37, true, (332833/1000000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (332833/1000000)⟩, ⟨27, true, (90959/500000)⟩, ⟨347, false, (20139/40000)⟩, ⟨127, true, (141613/1000000)⟩, ⟨267, true, (134821/1000000)⟩, ⟨126, true, (92813/500000)⟩, ⟨16, true, (21957/125000)⟩, ⟨469, true, (186601/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨37, true, (332833/1000000)⟩, ⟨27, true, (90959/500000)⟩, ⟨347, false, (20139/40000)⟩, ⟨127, true, (141613/1000000)⟩, ⟨267, true, (134821/1000000)⟩, ⟨126, true, (92813/500000)⟩, ⟨16, true, (21957/125000)⟩, ⟨469, true, (186601/1000000)⟩, ⟨467, true, (132217/1000000)⟩, ⟨26, true, (80263/500000)⟩, ⟨457, true, (18111/100000)⟩, ⟨456, true, (157119/1000000)⟩, ⟨679, true, (10429/100000)⟩, ⟨368, true, (62607/500000)⟩, ⟨236, true, (50091/500000)⟩, ⟨789, true, (48291/250000)⟩, ⟨479, true, (153233/1000000)⟩, ⟨478, true, (8289/62500)⟩, ⟨379, true, (59581/500000)⟩, ⟨367, true, (51617/500000)⟩, ⟨78, false, (277233/500000)⟩, ⟨134, false, (79309/125000)⟩, ⟨38, true, (76091/500000)⟩, ⟨269, true, (164607/1000000)⟩, ⟨58, true, (115019/250000)⟩, ⟨689, true, (17333/100000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨47, true, (43987/200000)⟩, ⟨136, true, (133107/1000000)⟩, ⟨257, true, (181443/1000000)⟩, ⟨268, true, (6983/62500)⟩, ⟨589, true, (113683/1000000)⟩, ⟨69, true, (177879/500000)⟩, ⟨18, true, (71919/200000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 36, 38, 39, 41, 43, 44, 45, 57, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 54, 16, 59, 79, 6, 32], ⟨67, true, (160467/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [39, 55, 17, 60, 79, 34, 73], ⟨78, true, (371639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 56, 18, 61, 60, 57, 27], ⟨678, true, (13323/125000)⟩⟩, ⟨.polynomial 53, [12, 82, 72], ⟨24, true, (173263/500000)⟩⟩, ⟨.polynomial 54, [5, 77, 71], ⟨29, true, (183959/500000)⟩⟩, ⟨.polynomial 0, [5, 78, 23], ⟨39, true, (108999/200000)⟩⟩, ⟨.polynomial 55, [33, 79, 22], ⟨49, true, (58271/125000)⟩⟩, ⟨.polynomial 56, [13, 81, 62], ⟨18, true, (45207/125000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (45207/125000)⟩, ⟨49, true, (58271/125000)⟩, ⟨39, true, (108999/200000)⟩, ⟨29, true, (183959/500000)⟩, ⟨24, true, (173263/500000)⟩, ⟨678, true, (13323/125000)⟩, ⟨78, true, (371639/1000000)⟩, ⟨67, true, (160467/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [7, 81, 20], ⟨69, true, (357757/1000000)⟩⟩, ⟨.polynomial 58, [78, 77, 20], ⟨245, true, (343119/1000000)⟩⟩, ⟨.polynomial 59, [79, 33, 17], ⟨249, true, (27763/62500)⟩⟩, ⟨.polynomial 60, [40, 14, 68], ⟨125, true, (52007/125000)⟩⟩, ⟨.polynomial 61, [17, 42, 67], ⟨128, true, (195177/500000)⟩⟩, ⟨.polynomial 62, [16, 80, 67], ⟨129, true, (327613/1000000)⟩⟩, ⟨.polynomial 90, [18, 44, 11], ⟨278, true, (353133/1000000)⟩⟩, ⟨.polynomial 63, [80, 34, 23], ⟨347, true, (328451/1000000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (328451/1000000)⟩, ⟨278, true, (353133/1000000)⟩, ⟨129, true, (327613/1000000)⟩, ⟨128, true, (195177/500000)⟩, ⟨125, true, (52007/125000)⟩, ⟨249, true, (27763/62500)⟩, ⟨245, true, (343119/1000000)⟩, ⟨69, true, (357757/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [81, 78, 23], ⟨349, true, (372601/1000000)⟩⟩, ⟨.polynomial 65, [45, 30, 72], ⟨138, true, (351321/1000000)⟩⟩, ⟨.polynomial 91, [55, 36, 72], ⟨139, true, (92471/250000)⟩⟩, ⟨.polynomial 66, [38, 32, 16], ⟨378, true, (41879/125000)⟩⟩, ⟨.polynomial 67, [33, 82, 45], ⟨389, true, (48943/125000)⟩⟩, ⟨.polynomial 68, [31, 80, 78], ⟨145, true, (36711/100000)⟩⟩, ⟨.polynomial 69, [81, 38, 76], ⟨149, true, (339233/1000000)⟩⟩, ⟨.polynomial 71, [49, 77, 38], ⟨189, true, (406393/1000000)⟩⟩]
def state44 : List Endpoint := [⟨189, true, (406393/1000000)⟩, ⟨149, true, (339233/1000000)⟩, ⟨145, true, (36711/100000)⟩, ⟨389, true, (48943/125000)⟩, ⟨378, true, (41879/125000)⟩, ⟨139, true, (92471/250000)⟩, ⟨138, true, (351321/1000000)⟩, ⟨349, true, (372601/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 2, [106, 96, 19, 46, 75], ⟨28, true, (7283/50000)⟩⟩, ⟨.polynomial 72, [107, 7, 60, 96, 77], ⟨123, true, (109289/1000000)⟩⟩, ⟨.polynomial 73, [108, 5, 20, 97, 78], ⟨239, true, (10149/62500)⟩⟩, ⟨.polynomial 74, [107, 5, 104, 93, 69], ⟨45, true, (267369/1000000)⟩⟩, ⟨.polynomial 6, [98, 85, 16, 87, 67], ⟨127, true, (70917/500000)⟩⟩, ⟨.polynomial 8, [107, 60, 101, 90, 78], ⟨489, true, (13753/125000)⟩⟩, ⟨.polynomial 76, [24, 97, 103, 3, 83], ⟨379, true, (29921/250000)⟩⟩, ⟨.polynomial 77, [24, 98, 104, 20, 84], ⟨479, true, (15403/100000)⟩⟩]
def state45 : List Endpoint := [⟨479, true, (15403/100000)⟩, ⟨379, true, (29921/250000)⟩, ⟨489, true, (13753/125000)⟩, ⟨127, true, (70917/500000)⟩, ⟨45, true, (267369/1000000)⟩, ⟨239, true, (10149/62500)⟩, ⟨123, true, (109289/1000000)⟩, ⟨28, true, (7283/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 13, [108, 2, 104, 92, 82], ⟨589, true, (22737/200000)⟩⟩, ⟨.polynomial 79, [50, 47, 13, 102, 97, 37, 35], ⟨268, true, (113179/1000000)⟩⟩, ⟨.polynomial 93, [58, 101, 1, 35, 110, 19, 82], ⟨257, true, (46289/250000)⟩⟩, ⟨.polynomial 80, [7, 63, 46, 70, 114, 98, 56], ⟨56, true, (203007/1000000)⟩⟩, ⟨.polynomial 17, [11, 98, 108, 50, 31, 49, 80], ⟨36, true, (5897/40000)⟩⟩, ⟨.polynomial 81, [24, 99, 13, 51, 23, 50, 81], ⟨136, true, (539/4000)⟩⟩, ⟨.polynomial 22, [118, 97, 115, 22, 73, 48, 80], ⟨47, true, (22083/100000)⟩⟩, ⟨.polynomial 28, [105, 94, 17, 52, 102, 97, 60], ⟨568, true, (10607/62500)⟩⟩]
def state46 : List Endpoint := [⟨568, true, (10607/62500)⟩, ⟨47, true, (22083/100000)⟩, ⟨136, true, (539/4000)⟩, ⟨36, true, (5897/40000)⟩, ⟨56, true, (203007/1000000)⟩, ⟨257, true, (46289/250000)⟩, ⟨268, true, (113179/1000000)⟩, ⟨589, true, (22737/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨568, true, (10607/62500)⟩, ⟨47, true, (22083/100000)⟩, ⟨136, true, (539/4000)⟩, ⟨36, true, (5897/40000)⟩, ⟨56, true, (203007/1000000)⟩, ⟨257, true, (46289/250000)⟩, ⟨268, true, (113179/1000000)⟩, ⟨589, true, (22737/200000)⟩, ⟨479, true, (15403/100000)⟩, ⟨379, true, (29921/250000)⟩, ⟨489, true, (13753/125000)⟩, ⟨127, true, (70917/500000)⟩, ⟨239, true, (10149/62500)⟩, ⟨123, true, (109289/1000000)⟩, ⟨28, true, (7283/50000)⟩, ⟨149, true, (339233/1000000)⟩, ⟨145, true, (36711/100000)⟩, ⟨378, true, (41879/125000)⟩, ⟨139, true, (92471/250000)⟩, ⟨349, true, (372601/1000000)⟩, ⟨347, true, (328451/1000000)⟩, ⟨249, true, (27763/62500)⟩, ⟨245, true, (343119/1000000)⟩, ⟨69, true, (357757/1000000)⟩, ⟨18, true, (45207/125000)⟩, ⟨29, true, (183959/500000)⟩, ⟨24, true, (173263/500000)⟩, ⟨678, true, (13323/125000)⟩, ⟨78, true, (371639/1000000)⟩, ⟨37, true, (332833/1000000)⟩, ⟨27, true, (90959/500000)⟩, ⟨347, false, (20139/40000)⟩, ⟨267, true, (134821/1000000)⟩, ⟨126, true, (92813/500000)⟩, ⟨467, true, (132217/1000000)⟩, ⟨368, true, (62607/500000)⟩, ⟨236, true, (50091/500000)⟩, ⟨78, false, (277233/500000)⟩, ⟨134, false, (79309/125000)⟩, ⟨269, true, (164607/1000000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 29, 30, 31, 32, 35, 36, 37, 38, 40, 41, 42, 44, 45, 48, 53, 54, 60, 61, 63, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 94, [15, 35, 18, 64, 19, 61, 38], ⟨689, true, (8789/50000)⟩⟩, ⟨.polynomial 32, [4, 86, 72], ⟨34, true, (13337/40000)⟩⟩, ⟨.polynomial 83, [31, 81, 11], ⟨39, true, (545517/1000000)⟩⟩, ⟨.polynomial 33, [4, 82, 11], ⟨49, true, (23393/50000)⟩⟩, ⟨.polynomial 84, [8, 84, 4], ⟨58, true, (465719/1000000)⟩⟩, ⟨.polynomial 38, [10, 16, 68], ⟨125, true, (41999/100000)⟩⟩, ⟨.polynomial 86, [39, 12, 67], ⟨128, true, (78361/200000)⟩⟩, ⟨.polynomial 39, [18, 80, 67], ⟨129, true, (163917/500000)⟩⟩]
def state47 : List Endpoint := [⟨129, true, (163917/500000)⟩, ⟨128, true, (78361/200000)⟩, ⟨125, true, (41999/100000)⟩, ⟨58, true, (465719/1000000)⟩, ⟨49, true, (23393/50000)⟩, ⟨39, true, (545517/1000000)⟩, ⟨34, true, (13337/40000)⟩, ⟨689, true, (8789/50000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 87, [40, 14, 35], ⟨278, true, (44323/125000)⟩⟩, ⟨.polynomial 40, [15, 48, 8], ⟨289, true, (226783/500000)⟩⟩, ⟨.polynomial 44, [75, 18, 70], ⟨149, true, (34003/100000)⟩⟩, ⟨.polynomial 47, [34, 70], ⟨269, true, (41383/250000)⟩⟩, ⟨.polynomial 48, [29, 49], ⟨38, true, (38361/250000)⟩⟩, ⟨.polynomial 51, [29], ⟨134, false, (63289/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [73, 87, 93, 44, 28, 69], ⟨78, false, (277097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [74, 88, 94, 45, 18, 51, 83], ⟨367, true, (103423/1000000)⟩⟩]
def state48 : List Endpoint := [⟨367, true, (103423/1000000)⟩, ⟨78, false, (277097/500000)⟩, ⟨134, false, (63289/100000)⟩, ⟨38, true, (38361/250000)⟩, ⟨269, true, (41383/250000)⟩, ⟨149, true, (34003/100000)⟩, ⟨289, true, (226783/500000)⟩, ⟨278, true, (44323/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [75, 89, 95, 46, 13, 28], ⟨379, true, (29943/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [76, 90, 96, 47, 101, 60, 27], ⟨478, true, (66317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [77, 91, 97, 48, 14, 39], ⟨479, true, (38579/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [78, 92, 98, 49, 97, 9], ⟨789, true, (194161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 19, 43, 100, 108, 97, 32], ⟨236, true, (803/8000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [76, 1, 100, 49, 109, 98, 33], ⟨237, true, (122473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 56, 54, 97, 99, 92, 39], ⟨368, true, (3923/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [77, 23, 29, 97, 96, 85, 3], ⟨679, true, (52201/500000)⟩⟩]
def state49 : List Endpoint := [⟨679, true, (52201/500000)⟩, ⟨368, true, (3923/31250)⟩, ⟨237, true, (122473/1000000)⟩, ⟨236, true, (803/8000)⟩, ⟨789, true, (194161/1000000)⟩, ⟨479, true, (38579/250000)⟩, ⟨478, true, (66317/500000)⟩, ⟨379, true, (29943/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [77, 85, 30, 57, 46, 40, 91], ⟨456, true, (39517/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [77, 85, 98, 36, 47, 41, 91], ⟨457, true, (181773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [57, 60, 10, 97, 114, 52, 56], ⟨26, true, (161503/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [75, 88, 4, 29, 47, 92, 9], ⟨467, true, (66237/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [76, 89, 5, 30, 47, 17, 38], ⟨469, true, (187261/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [76, 28, 97, 6, 71, 53, 110], ⟨16, true, (88297/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [77, 29, 98, 7, 43, 23, 22], ⟨126, true, (23391/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [78, 30, 99, 8, 9, 22, 104], ⟨267, true, (27153/200000)⟩⟩]
def state50 : List Endpoint := [⟨267, true, (27153/200000)⟩, ⟨126, true, (23391/125000)⟩, ⟨16, true, (88297/500000)⟩, ⟨469, true, (187261/1000000)⟩, ⟨467, true, (66237/500000)⟩, ⟨26, true, (161503/1000000)⟩, ⟨457, true, (181773/1000000)⟩, ⟨456, true, (39517/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨267, true, (27153/200000)⟩, ⟨126, true, (23391/125000)⟩, ⟨16, true, (88297/500000)⟩, ⟨469, true, (187261/1000000)⟩, ⟨467, true, (66237/500000)⟩, ⟨26, true, (161503/1000000)⟩, ⟨457, true, (181773/1000000)⟩, ⟨456, true, (39517/250000)⟩, ⟨679, true, (52201/500000)⟩, ⟨368, true, (3923/31250)⟩, ⟨236, true, (803/8000)⟩, ⟨789, true, (194161/1000000)⟩, ⟨479, true, (38579/250000)⟩, ⟨478, true, (66317/500000)⟩, ⟨379, true, (29943/250000)⟩, ⟨367, true, (103423/1000000)⟩, ⟨78, false, (277097/500000)⟩, ⟨134, false, (63289/100000)⟩, ⟨38, true, (38361/250000)⟩, ⟨269, true, (41383/250000)⟩, ⟨125, true, (41999/100000)⟩, ⟨58, true, (465719/1000000)⟩, ⟨39, true, (545517/1000000)⟩, ⟨34, true, (13337/40000)⟩, ⟨689, true, (8789/50000)⟩, ⟨47, true, (22083/100000)⟩, ⟨136, true, (539/4000)⟩, ⟨257, true, (46289/250000)⟩, ⟨268, true, (113179/1000000)⟩, ⟨589, true, (22737/200000)⟩, ⟨69, true, (357757/1000000)⟩, ⟨18, true, (45207/125000)⟩, ⟨29, true, (183959/500000)⟩, ⟨24, true, (173263/500000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 29, 30, 31, 33, 34, 37, 38, 39, 55, 56, 57, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [40, 57, 59, 6, 70, 20], ⟨127, true, (71239/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [41, 58, 60, 7, 45, 18], ⟨347, false, (502411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [41, 56, 14, 61, 35, 83, 34], ⟨27, true, (182367/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 57, 15, 62, 26, 39, 25], ⟨37, true, (13331/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 58, 16, 63, 83, 6, 34], ⟨67, true, (161231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 59, 17, 64, 83, 36, 77], ⟨78, true, (46547/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 60, 18, 65, 64, 61, 30], ⟨678, true, (106999/1000000)⟩⟩, ⟨.polynomial 53, [12, 86, 76], ⟨24, true, (347503/1000000)⟩⟩]
def state51 : List Endpoint := [⟨24, true, (347503/1000000)⟩, ⟨678, true, (106999/1000000)⟩, ⟨78, true, (46547/125000)⟩, ⟨67, true, (161231/1000000)⟩, ⟨37, true, (13331/40000)⟩, ⟨27, true, (182367/1000000)⟩, ⟨347, false, (502411/1000000)⟩, ⟨127, true, (71239/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [5, 81, 75], ⟨29, true, (368367/1000000)⟩⟩, ⟨.polynomial 0, [5, 82, 23], ⟨39, true, (546047/1000000)⟩⟩, ⟨.polynomial 55, [35, 83, 22], ⟨49, true, (234073/500000)⟩⟩, ⟨.polynomial 56, [13, 85, 66], ⟨18, true, (181297/500000)⟩⟩, ⟨.polynomial 57, [7, 85, 20], ⟨69, true, (358633/1000000)⟩⟩, ⟨.polynomial 58, [82, 81, 20], ⟨245, true, (86017/250000)⟩⟩, ⟨.polynomial 59, [83, 33, 17], ⟨249, true, (445793/1000000)⟩⟩, ⟨.polynomial 60, [42, 14, 72], ⟨125, true, (210317/500000)⟩⟩]
def state52 : List Endpoint := [⟨125, true, (210317/500000)⟩, ⟨249, true, (445793/1000000)⟩, ⟨245, true, (86017/250000)⟩, ⟨69, true, (358633/1000000)⟩, ⟨18, true, (181297/500000)⟩, ⟨49, true, (234073/500000)⟩, ⟨39, true, (546047/1000000)⟩, ⟨29, true, (368367/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 61, [17, 44, 71], ⟨128, true, (393307/1000000)⟩⟩, ⟨.polynomial 62, [16, 84, 71], ⟨129, true, (164239/500000)⟩⟩, ⟨.polynomial 90, [18, 46, 11], ⟨278, true, (355943/1000000)⟩⟩, ⟨.polynomial 63, [84, 34, 23], ⟨347, true, (328897/1000000)⟩⟩, ⟨.polynomial 64, [85, 82, 23], ⟨349, true, (373261/1000000)⟩⟩, ⟨.polynomial 65, [47, 30, 76], ⟨138, true, (176643/500000)⟩⟩, ⟨.polynomial 91, [60, 36, 76], ⟨139, true, (185247/500000)⟩⟩, ⟨.polynomial 66, [38, 32, 16], ⟨378, true, (167979/500000)⟩⟩]
def state53 : List Endpoint := [⟨378, true, (167979/500000)⟩, ⟨139, true, (185247/500000)⟩, ⟨138, true, (176643/500000)⟩, ⟨349, true, (373261/1000000)⟩, ⟨347, true, (328897/1000000)⟩, ⟨278, true, (355943/1000000)⟩, ⟨129, true, (164239/500000)⟩, ⟨128, true, (393307/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 67, [33, 86, 48], ⟨389, true, (98579/250000)⟩⟩, ⟨.polynomial 68, [31, 84, 82], ⟨145, true, (367773/1000000)⟩⟩, ⟨.polynomial 69, [85, 38, 80], ⟨149, true, (85079/250000)⟩⟩, ⟨.polynomial 71, [61, 81, 38], ⟨189, true, (40739/100000)⟩⟩, ⟨.polynomial 2, [110, 100, 19, 46, 79], ⟨28, true, (2286/15625)⟩⟩, ⟨.polynomial 72, [111, 7, 65, 100, 81], ⟨123, true, (10963/100000)⟩⟩, ⟨.polynomial 73, [112, 5, 20, 101, 82], ⟨239, true, (163047/1000000)⟩⟩, ⟨.polynomial 74, [111, 5, 108, 97, 74], ⟨45, true, (10711/40000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (10711/40000)⟩, ⟨239, true, (163047/1000000)⟩, ⟨123, true, (10963/100000)⟩, ⟨28, true, (2286/15625)⟩, ⟨189, true, (40739/100000)⟩, ⟨149, true, (85079/250000)⟩, ⟨145, true, (367773/1000000)⟩, ⟨389, true, (98579/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 6, [102, 89, 16, 91, 72], ⟨127, true, (142583/1000000)⟩⟩, ⟨.polynomial 8, [111, 62, 105, 94, 83], ⟨489, true, (4401/40000)⟩⟩, ⟨.polynomial 76, [24, 101, 107, 3, 87], ⟨379, true, (59987/500000)⟩⟩, ⟨.polynomial 77, [24, 102, 108, 20, 88], ⟨479, true, (154633/1000000)⟩⟩, ⟨.polynomial 79, [49, 46, 12, 105, 100, 36, 34], ⟨268, true, (113817/1000000)⟩⟩, ⟨.polynomial 93, [58, 104, 66, 34, 113, 18, 86], ⟨257, true, (186711/1000000)⟩⟩, ⟨.polynomial 80, [6, 64, 45, 74, 117, 101, 55], ⟨56, true, (204713/1000000)⟩⟩, ⟨.polynomial 17, [10, 101, 111, 49, 30, 48, 84], ⟨36, true, (73923/500000)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (73923/500000)⟩, ⟨56, true, (204713/1000000)⟩, ⟨257, true, (186711/1000000)⟩, ⟨268, true, (113817/1000000)⟩, ⟨479, true, (154633/1000000)⟩, ⟨379, true, (59987/500000)⟩, ⟨489, true, (4401/40000)⟩, ⟨127, true, (142583/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨36, true, (73923/500000)⟩, ⟨56, true, (204713/1000000)⟩, ⟨257, true, (186711/1000000)⟩, ⟨268, true, (113817/1000000)⟩, ⟨479, true, (154633/1000000)⟩, ⟨379, true, (59987/500000)⟩, ⟨489, true, (4401/40000)⟩, ⟨127, true, (142583/1000000)⟩, ⟨239, true, (163047/1000000)⟩, ⟨123, true, (10963/100000)⟩, ⟨28, true, (2286/15625)⟩, ⟨189, true, (40739/100000)⟩, ⟨149, true, (85079/250000)⟩, ⟨145, true, (367773/1000000)⟩, ⟨378, true, (167979/500000)⟩, ⟨139, true, (185247/500000)⟩, ⟨349, true, (373261/1000000)⟩, ⟨347, true, (328897/1000000)⟩, ⟨129, true, (164239/500000)⟩, ⟨128, true, (393307/1000000)⟩, ⟨249, true, (445793/1000000)⟩, ⟨245, true, (86017/250000)⟩, ⟨69, true, (358633/1000000)⟩, ⟨18, true, (181297/500000)⟩, ⟨29, true, (368367/1000000)⟩, ⟨24, true, (347503/1000000)⟩, ⟨678, true, (106999/1000000)⟩, ⟨78, true, (46547/125000)⟩, ⟨37, true, (13331/40000)⟩, ⟨27, true, (182367/1000000)⟩, ⟨347, false, (502411/1000000)⟩, ⟨267, true, (27153/200000)⟩, ⟨126, true, (23391/125000)⟩, ⟨467, true, (66237/500000)⟩, ⟨457, true, (181773/1000000)⟩, ⟨368, true, (3923/31250)⟩, ⟨236, true, (803/8000)⟩, ⟨78, false, (277097/500000)⟩, ⟨134, false, (63289/100000)⟩, ⟨269, true, (41383/250000)⟩, ⟨589, true, (22737/200000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 40, 41, 44, 46, 49, 50, 56, 57, 59, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [19, 68, 11, 36, 18, 35, 52], ⟨136, true, (16939/125000)⟩⟩, ⟨.polynomial 22, [87, 66, 84, 18, 44, 35, 51], ⟨47, true, (110593/500000)⟩⟩, ⟨.polynomial 28, [74, 63, 15, 37, 71, 66, 40], ⟨568, true, (34091/200000)⟩⟩, ⟨.polynomial 94, [15, 38, 18, 67, 19, 64, 41], ⟨689, true, (176793/1000000)⟩⟩, ⟨.polynomial 32, [4, 89, 75], ⟨34, true, (166923/500000)⟩⟩, ⟨.polynomial 83, [33, 84, 10], ⟨39, true, (546249/1000000)⟩⟩, ⟨.polynomial 33, [4, 85, 10], ⟨49, true, (468819/1000000)⟩⟩, ⟨.polynomial 84, [8, 87, 4], ⟨58, true, (58521/125000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (58521/125000)⟩, ⟨49, true, (468819/1000000)⟩, ⟨39, true, (546249/1000000)⟩, ⟨34, true, (166923/500000)⟩, ⟨689, true, (176793/1000000)⟩, ⟨568, true, (34091/200000)⟩, ⟨47, true, (110593/500000)⟩, ⟨136, true, (16939/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 38, [10, 15, 71], ⟨125, true, (211147/500000)⟩⟩, ⟨.polynomial 86, [41, 12, 70], ⟨128, true, (78789/200000)⟩⟩, ⟨.polynomial 39, [17, 83, 70], ⟨129, true, (328583/1000000)⟩⟩, ⟨.polynomial 87, [42, 14, 37], ⟨278, true, (356581/1000000)⟩⟩, ⟨.polynomial 40, [15, 51, 8], ⟨289, true, (228071/500000)⟩⟩, ⟨.polynomial 44, [78, 17, 73], ⟨149, true, (340633/1000000)⟩⟩, ⟨.polynomial 47, [36, 73], ⟨269, true, (165937/1000000)⟩⟩, ⟨.polynomial 48, [29, 52], ⟨38, true, (76979/500000)⟩⟩]
def state57 : List Endpoint := [⟨38, true, (76979/500000)⟩, ⟨269, true, (165937/1000000)⟩, ⟨149, true, (340633/1000000)⟩, ⟨289, true, (228071/500000)⟩, ⟨278, true, (356581/1000000)⟩, ⟨129, true, (328583/1000000)⟩, ⟨128, true, (78789/200000)⟩, ⟨125, true, (211147/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 51, [29], ⟨134, false, (632227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [76, 90, 96, 46, 27, 73], ⟨78, false, (110817/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [77, 91, 97, 47, 18, 54, 86], ⟨367, true, (103527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [78, 92, 98, 48, 13, 27], ⟨379, true, (15001/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [79, 93, 99, 49, 104, 64, 26], ⟨478, true, (33161/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [80, 94, 100, 50, 14, 41], ⟨479, true, (154747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [81, 95, 101, 51, 100, 9], ⟨789, true, (194597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 19, 45, 103, 111, 100, 31], ⟨236, true, (20089/200000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (20089/200000)⟩, ⟨789, true, (194597/1000000)⟩, ⟨479, true, (154747/1000000)⟩, ⟨478, true, (33161/250000)⟩, ⟨379, true, (15001/125000)⟩, ⟨367, true, (103527/1000000)⟩, ⟨78, false, (110817/200000)⟩, ⟨134, false, (632227/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [80, 1, 103, 51, 112, 101, 32], ⟨237, true, (122813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [67, 58, 56, 100, 102, 95, 39], ⟨368, true, (125661/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [81, 23, 29, 100, 99, 88, 3], ⟨679, true, (104451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [81, 88, 30, 59, 48, 40, 94], ⟨456, true, (79237/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [81, 88, 101, 35, 49, 41, 94], ⟨457, true, (91023/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [59, 62, 10, 100, 117, 54, 58], ⟨26, true, (32397/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [79, 91, 4, 29, 47, 95, 9], ⟨467, true, (6629/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [80, 92, 5, 30, 47, 17, 37], ⟨469, true, (93751/500000)⟩⟩]
def state59 : List Endpoint := [⟨469, true, (93751/500000)⟩, ⟨467, true, (6629/50000)⟩, ⟨26, true, (32397/200000)⟩, ⟨457, true, (91023/500000)⟩, ⟨456, true, (79237/500000)⟩, ⟨679, true, (104451/1000000)⟩, ⟨368, true, (125661/1000000)⟩, ⟨237, true, (122813/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨469, true, (93751/500000)⟩, ⟨467, true, (6629/50000)⟩, ⟨26, true, (32397/200000)⟩, ⟨457, true, (91023/500000)⟩, ⟨456, true, (79237/500000)⟩, ⟨679, true, (104451/1000000)⟩, ⟨368, true, (125661/1000000)⟩, ⟨237, true, (122813/1000000)⟩, ⟨236, true, (20089/200000)⟩, ⟨789, true, (194597/1000000)⟩, ⟨479, true, (154747/1000000)⟩, ⟨478, true, (33161/250000)⟩, ⟨379, true, (15001/125000)⟩, ⟨367, true, (103527/1000000)⟩, ⟨78, false, (110817/200000)⟩, ⟨134, false, (632227/1000000)⟩, ⟨38, true, (76979/500000)⟩, ⟨269, true, (165937/1000000)⟩, ⟨278, true, (356581/1000000)⟩, ⟨129, true, (328583/1000000)⟩, ⟨128, true, (78789/200000)⟩, ⟨125, true, (211147/500000)⟩, ⟨58, true, (58521/125000)⟩, ⟨39, true, (546249/1000000)⟩, ⟨34, true, (166923/500000)⟩, ⟨689, true, (176793/1000000)⟩, ⟨47, true, (110593/500000)⟩, ⟨136, true, (16939/125000)⟩, ⟨257, true, (186711/1000000)⟩, ⟨268, true, (113817/1000000)⟩, ⟨489, true, (4401/40000)⟩, ⟨123, true, (10963/100000)⟩, ⟨69, true, (358633/1000000)⟩, ⟨18, true, (181297/500000)⟩, ⟨29, true, (368367/1000000)⟩, ⟨24, true, (347503/1000000)⟩, ⟨589, true, (22737/200000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 34, 35, 38, 41, 54, 55, 56, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [44, 25, 64, 6, 39, 33, 77], ⟨16, true, (176993/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [45, 26, 65, 7, 32, 21, 20], ⟨126, true, (7513/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [46, 27, 66, 8, 9, 20, 71], ⟨267, true, (34041/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [46, 62, 64, 6, 75, 24], ⟨127, true, (28571/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 63, 65, 7, 51, 19], ⟨347, false, (250983/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [47, 61, 15, 66, 40, 88, 39], ⟨27, true, (11413/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [48, 62, 16, 67, 30, 45, 29], ⟨37, true, (33347/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 63, 17, 68, 88, 6, 39], ⟨67, true, (161557/1000000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (161557/1000000)⟩, ⟨37, true, (33347/100000)⟩, ⟨27, true, (11413/62500)⟩, ⟨347, false, (250983/500000)⟩, ⟨127, true, (28571/200000)⟩, ⟨267, true, (34041/250000)⟩, ⟨126, true, (7513/40000)⟩, ⟨16, true, (176993/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [50, 64, 18, 69, 88, 41, 82], ⟨78, true, (74541/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 65, 19, 70, 69, 66, 34], ⟨678, true, (10717/100000)⟩⟩, ⟨.polynomial 53, [12, 91, 81], ⟨24, true, (69597/200000)⟩⟩, ⟨.polynomial 54, [5, 86, 80], ⟨29, true, (11519/31250)⟩⟩, ⟨.polynomial 0, [5, 87, 24], ⟨39, true, (273239/500000)⟩⟩, ⟨.polynomial 55, [39, 88, 23], ⟨49, true, (468933/1000000)⟩⟩, ⟨.polynomial 56, [13, 90, 71], ⟨18, true, (362993/1000000)⟩⟩, ⟨.polynomial 57, [7, 90, 20], ⟨69, true, (11219/31250)⟩⟩]
def state61 : List Endpoint := [⟨69, true, (11219/31250)⟩, ⟨18, true, (362993/1000000)⟩, ⟨49, true, (468933/1000000)⟩, ⟨39, true, (273239/500000)⟩, ⟨29, true, (11519/31250)⟩, ⟨24, true, (69597/200000)⟩, ⟨678, true, (10717/100000)⟩, ⟨78, true, (74541/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 58, [87, 86, 20], ⟨245, true, (172237/500000)⟩⟩, ⟨.polynomial 59, [88, 34, 17], ⟨249, true, (446439/1000000)⟩⟩, ⟨.polynomial 60, [46, 14, 77], ⟨125, true, (211283/500000)⟩⟩, ⟨.polynomial 61, [17, 48, 76], ⟨128, true, (197321/500000)⟩⟩, ⟨.polynomial 62, [16, 89, 76], ⟨129, true, (65771/200000)⟩⟩, ⟨.polynomial 90, [18, 50, 11], ⟨278, true, (357151/1000000)⟩⟩, ⟨.polynomial 63, [89, 35, 23], ⟨347, true, (329107/1000000)⟩⟩, ⟨.polynomial 64, [90, 87, 23], ⟨349, true, (186751/500000)⟩⟩]
def state62 : List Endpoint := [⟨349, true, (186751/500000)⟩, ⟨347, true, (329107/1000000)⟩, ⟨278, true, (357151/1000000)⟩, ⟨129, true, (65771/200000)⟩, ⟨128, true, (197321/500000)⟩, ⟨125, true, (211283/500000)⟩, ⟨249, true, (446439/1000000)⟩, ⟨245, true, (172237/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [51, 30, 81], ⟨138, true, (354173/1000000)⟩⟩, ⟨.polynomial 91, [66, 37, 81], ⟨139, true, (37073/100000)⟩⟩, ⟨.polynomial 66, [39, 32, 16], ⟨378, true, (168179/500000)⟩⟩, ⟨.polynomial 67, [33, 91, 52], ⟨389, true, (197727/500000)⟩⟩, ⟨.polynomial 68, [31, 89, 87], ⟨145, true, (184023/500000)⟩⟩, ⟨.polynomial 69, [90, 39, 85], ⟨149, true, (340747/1000000)⟩⟩, ⟨.polynomial 71, [67, 86, 39], ⟨189, true, (203913/500000)⟩⟩, ⟨.polynomial 2, [115, 105, 19, 47, 84], ⟨28, true, (73289/500000)⟩⟩]
def state63 : List Endpoint := [⟨28, true, (73289/500000)⟩, ⟨189, true, (203913/500000)⟩, ⟨149, true, (340747/1000000)⟩, ⟨145, true, (184023/500000)⟩, ⟨389, true, (197727/500000)⟩, ⟨378, true, (168179/500000)⟩, ⟨139, true, (37073/100000)⟩, ⟨138, true, (354173/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 72, [116, 7, 71, 105, 86], ⟨123, true, (13723/125000)⟩⟩, ⟨.polynomial 73, [117, 5, 20, 106, 87], ⟨239, true, (163319/1000000)⟩⟩, ⟨.polynomial 74, [116, 5, 113, 102, 80], ⟨45, true, (133971/500000)⟩⟩, ⟨.polynomial 6, [107, 94, 16, 96, 78], ⟨127, true, (1429/10000)⟩⟩, ⟨.polynomial 76, [23, 105, 111, 2, 91], ⟨379, true, (120093/1000000)⟩⟩, ⟨.polynomial 77, [23, 106, 112, 19, 92], ⟨479, true, (1239/8000)⟩⟩, ⟨.polynomial 79, [49, 46, 11, 109, 104, 35, 33], ⟨268, true, (114087/1000000)⟩⟩, ⟨.polynomial 93, [61, 108, 75, 33, 117, 17, 91], ⟨257, true, (46847/250000)⟩⟩]
def state64 : List Endpoint := [⟨257, true, (46847/250000)⟩, ⟨268, true, (114087/1000000)⟩, ⟨479, true, (1239/8000)⟩, ⟨379, true, (120093/1000000)⟩, ⟨127, true, (1429/10000)⟩, ⟨45, true, (133971/500000)⟩, ⟨239, true, (163319/1000000)⟩, ⟨123, true, (13723/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨257, true, (46847/250000)⟩, ⟨268, true, (114087/1000000)⟩, ⟨479, true, (1239/8000)⟩, ⟨379, true, (120093/1000000)⟩, ⟨127, true, (1429/10000)⟩, ⟨45, true, (133971/500000)⟩, ⟨239, true, (163319/1000000)⟩, ⟨123, true, (13723/125000)⟩, ⟨28, true, (73289/500000)⟩, ⟨189, true, (203913/500000)⟩, ⟨149, true, (340747/1000000)⟩, ⟨145, true, (184023/500000)⟩, ⟨378, true, (168179/500000)⟩, ⟨139, true, (37073/100000)⟩, ⟨349, true, (186751/500000)⟩, ⟨347, true, (329107/1000000)⟩, ⟨129, true, (65771/200000)⟩, ⟨128, true, (197321/500000)⟩, ⟨249, true, (446439/1000000)⟩, ⟨245, true, (172237/500000)⟩, ⟨69, true, (11219/31250)⟩, ⟨18, true, (362993/1000000)⟩, ⟨29, true, (11519/31250)⟩, ⟨24, true, (69597/200000)⟩, ⟨678, true, (10717/100000)⟩, ⟨78, true, (74541/200000)⟩, ⟨37, true, (33347/100000)⟩, ⟨27, true, (11413/62500)⟩, ⟨347, false, (250983/500000)⟩, ⟨267, true, (34041/250000)⟩, ⟨126, true, (7513/40000)⟩, ⟨467, true, (6629/50000)⟩, ⟨457, true, (91023/500000)⟩, ⟨456, true, (79237/500000)⟩, ⟨368, true, (125661/1000000)⟩, ⟨236, true, (20089/200000)⟩, ⟨78, false, (110817/200000)⟩, ⟨134, false, (632227/1000000)⟩, ⟨269, true, (165937/1000000)⟩, ⟨136, true, (16939/125000)⟩, ⟨489, true, (4401/40000)⟩, ⟨589, true, (22737/200000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 35, 37, 38, 41, 43, 44, 46, 48, 54, 55, 57, 67, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 80, [5, 39, 33, 44, 86, 70, 37], ⟨56, true, (41093/200000)⟩⟩, ⟨.polynomial 17, [9, 70, 80, 36, 23, 35, 54], ⟨36, true, (74009/500000)⟩⟩, ⟨.polynomial 81, [19, 71, 11, 37, 18, 36, 55], ⟨136, true, (135837/1000000)⟩⟩, ⟨.polynomial 22, [90, 69, 87, 18, 47, 35, 54], ⟨47, true, (110671/500000)⟩⟩, ⟨.polynomial 28, [77, 66, 15, 38, 74, 69, 41], ⟨568, true, (4269/25000)⟩⟩, ⟨.polynomial 94, [15, 39, 18, 70, 19, 67, 42], ⟨689, true, (88601/500000)⟩⟩, ⟨.polynomial 32, [4, 92, 78], ⟨34, true, (167009/500000)⟩⟩, ⟨.polynomial 83, [33, 87, 10], ⟨39, true, (546563/1000000)⟩⟩]
def state65 : List Endpoint := [⟨39, true, (546563/1000000)⟩, ⟨34, true, (167009/500000)⟩, ⟨689, true, (88601/500000)⟩, ⟨568, true, (4269/25000)⟩, ⟨47, true, (110671/500000)⟩, ⟨136, true, (135837/1000000)⟩, ⟨36, true, (74009/500000)⟩, ⟨56, true, (41093/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 33, [4, 88, 10], ⟨49, true, (469217/1000000)⟩⟩, ⟨.polynomial 84, [8, 90, 4], ⟨58, true, (18769/40000)⟩⟩, ⟨.polynomial 38, [10, 14, 74], ⟨125, true, (52911/125000)⟩⟩, ⟨.polynomial 86, [41, 12, 73], ⟨128, true, (12341/31250)⟩⟩, ⟨.polynomial 39, [16, 86, 73], ⟨129, true, (3289/10000)⟩⟩, ⟨.polynomial 87, [42, 14, 37], ⟨278, true, (357421/1000000)⟩⟩, ⟨.polynomial 40, [15, 52, 8], ⟨289, true, (228613/500000)⟩⟩, ⟨.polynomial 44, [81, 17, 76], ⟨149, true, (2727/8000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (2727/8000)⟩, ⟨289, true, (228613/500000)⟩, ⟨278, true, (357421/1000000)⟩, ⟨129, true, (3289/10000)⟩, ⟨128, true, (12341/31250)⟩, ⟨125, true, (52911/125000)⟩, ⟨58, true, (18769/40000)⟩, ⟨49, true, (469217/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 47, [36, 76], ⟨269, true, (166111/1000000)⟩⟩, ⟨.polynomial 48, [29, 53], ⟨38, true, (154177/1000000)⟩⟩, ⟨.polynomial 51, [29], ⟨134, false, (315977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [79, 93, 99, 46, 27, 76], ⟨78, false, (554039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [80, 94, 100, 47, 18, 55, 89], ⟨367, true, (6473/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [81, 95, 101, 48, 13, 27], ⟨379, true, (30027/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [82, 96, 102, 49, 107, 67, 62], ⟨478, true, (132649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [83, 97, 103, 50, 14, 41], ⟨479, true, (154923/1000000)⟩⟩]
def state67 : List Endpoint := [⟨479, true, (154923/1000000)⟩, ⟨478, true, (132649/1000000)⟩, ⟨379, true, (30027/250000)⟩, ⟨367, true, (6473/62500)⟩, ⟨78, false, (554039/1000000)⟩, ⟨134, false, (315977/500000)⟩, ⟨38, true, (154177/1000000)⟩, ⟨269, true, (166111/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [84, 98, 104, 51, 103, 9], ⟨789, true, (194781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 19, 45, 106, 114, 103, 31], ⟨236, true, (50237/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [83, 1, 106, 51, 115, 104, 32], ⟨237, true, (24591/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [70, 58, 56, 103, 105, 98, 39], ⟨368, true, (62857/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [84, 23, 29, 103, 102, 91, 3], ⟨679, true, (13059/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [84, 91, 30, 59, 48, 40, 97], ⟨456, true, (31729/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [84, 91, 104, 34, 49, 41, 97], ⟨457, true, (182161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [59, 62, 10, 103, 120, 54, 58], ⟨26, true, (162211/1000000)⟩⟩]
def state68 : List Endpoint := [⟨26, true, (162211/1000000)⟩, ⟨457, true, (182161/1000000)⟩, ⟨456, true, (31729/200000)⟩, ⟨679, true, (13059/125000)⟩, ⟨368, true, (62857/500000)⟩, ⟨237, true, (24591/200000)⟩, ⟨236, true, (50237/500000)⟩, ⟨789, true, (194781/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨26, true, (162211/1000000)⟩, ⟨457, true, (182161/1000000)⟩, ⟨456, true, (31729/200000)⟩, ⟨679, true, (13059/125000)⟩, ⟨368, true, (62857/500000)⟩, ⟨237, true, (24591/200000)⟩, ⟨236, true, (50237/500000)⟩, ⟨789, true, (194781/1000000)⟩, ⟨479, true, (154923/1000000)⟩, ⟨478, true, (132649/1000000)⟩, ⟨379, true, (30027/250000)⟩, ⟨367, true, (6473/62500)⟩, ⟨78, false, (554039/1000000)⟩, ⟨134, false, (315977/500000)⟩, ⟨38, true, (154177/1000000)⟩, ⟨269, true, (166111/1000000)⟩, ⟨149, true, (2727/8000)⟩, ⟨278, true, (357421/1000000)⟩, ⟨129, true, (3289/10000)⟩, ⟨128, true, (12341/31250)⟩, ⟨125, true, (52911/125000)⟩, ⟨58, true, (18769/40000)⟩, ⟨39, true, (546563/1000000)⟩, ⟨34, true, (167009/500000)⟩, ⟨689, true, (88601/500000)⟩, ⟨47, true, (110671/500000)⟩, ⟨136, true, (135837/1000000)⟩, ⟨257, true, (46847/250000)⟩, ⟨268, true, (114087/1000000)⟩, ⟨123, true, (13723/125000)⟩, ⟨349, true, (186751/500000)⟩, ⟨347, true, (329107/1000000)⟩, ⟨69, true, (11219/31250)⟩, ⟨18, true, (362993/1000000)⟩, ⟨29, true, (11519/31250)⟩, ⟨24, true, (69597/200000)⟩, ⟨489, true, (4401/40000)⟩, ⟨589, true, (22737/200000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 39, 46, 47, 52, 53, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [46, 58, 4, 26, 31, 62, 9], ⟨467, true, (33157/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [47, 59, 5, 27, 31, 17, 37], ⟨469, true, (46899/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [47, 26, 67, 6, 42, 35, 80], ⟨16, true, (177157/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [48, 27, 68, 7, 32, 22, 21], ⟨126, true, (37627/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [49, 28, 69, 8, 9, 21, 74], ⟨267, true, (34083/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [49, 65, 67, 6, 78, 25], ⟨127, true, (71509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 66, 68, 7, 54, 19], ⟨347, false, (250891/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [50, 64, 15, 69, 42, 91, 41], ⟨27, true, (18273/100000)⟩⟩]
def state69 : List Endpoint := [⟨27, true, (18273/100000)⟩, ⟨347, false, (250891/500000)⟩, ⟨127, true, (71509/500000)⟩, ⟨267, true, (34083/250000)⟩, ⟨126, true, (37627/200000)⟩, ⟨16, true, (177157/1000000)⟩, ⟨469, true, (46899/250000)⟩, ⟨467, true, (33157/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [51, 65, 16, 70, 31, 48, 30], ⟨37, true, (20847/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [52, 66, 17, 71, 91, 6, 41], ⟨67, true, (161693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [53, 67, 18, 72, 91, 43, 85], ⟨78, true, (93211/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [54, 68, 19, 73, 72, 69, 35], ⟨678, true, (107239/1000000)⟩⟩, ⟨.polynomial 53, [12, 94, 84], ⟨24, true, (348211/1000000)⟩⟩, ⟨.polynomial 54, [5, 89, 83], ⟨29, true, (36873/100000)⟩⟩, ⟨.polynomial 0, [5, 90, 24], ⟨39, true, (27333/50000)⟩⟩, ⟨.polynomial 55, [40, 91, 23], ⟨49, true, (93853/200000)⟩⟩]
def state70 : List Endpoint := [⟨49, true, (93853/200000)⟩, ⟨39, true, (27333/50000)⟩, ⟨29, true, (36873/100000)⟩, ⟨24, true, (348211/1000000)⟩, ⟨678, true, (107239/1000000)⟩, ⟨78, true, (93211/250000)⟩, ⟨67, true, (161693/1000000)⟩, ⟨37, true, (20847/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 56, [13, 93, 74], ⟨18, true, (363157/1000000)⟩⟩, ⟨.polynomial 57, [7, 93, 20], ⟨69, true, (71833/200000)⟩⟩, ⟨.polynomial 58, [90, 89, 20], ⟨245, true, (68929/200000)⟩⟩, ⟨.polynomial 59, [91, 34, 17], ⟨249, true, (446707/1000000)⟩⟩, ⟨.polynomial 60, [47, 14, 80], ⟨125, true, (211703/500000)⟩⟩, ⟨.polynomial 61, [17, 49, 79], ⟨128, true, (197611/500000)⟩⟩, ⟨.polynomial 62, [16, 92, 79], ⟨129, true, (164509/500000)⟩⟩, ⟨.polynomial 90, [18, 51, 11], ⟨278, true, (178829/500000)⟩⟩]
def state71 : List Endpoint := [⟨278, true, (178829/500000)⟩, ⟨129, true, (164509/500000)⟩, ⟨128, true, (197611/500000)⟩, ⟨125, true, (211703/500000)⟩, ⟨249, true, (446707/1000000)⟩, ⟨245, true, (68929/200000)⟩, ⟨69, true, (71833/200000)⟩, ⟨18, true, (363157/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 63, [92, 35, 23], ⟨347, true, (82299/250000)⟩⟩, ⟨.polynomial 64, [93, 90, 23], ⟨349, true, (93399/250000)⟩⟩, ⟨.polynomial 65, [52, 30, 84], ⟨138, true, (354551/1000000)⟩⟩, ⟨.polynomial 91, [69, 37, 84], ⟨139, true, (37083/100000)⟩⟩, ⟨.polynomial 66, [39, 32, 16], ⟨378, true, (336521/1000000)⟩⟩, ⟨.polynomial 67, [33, 94, 53], ⟨389, true, (98979/250000)⟩⟩, ⟨.polynomial 68, [31, 92, 90], ⟨145, true, (368161/1000000)⟩⟩, ⟨.polynomial 69, [93, 39, 88], ⟨149, true, (340923/1000000)⟩⟩]
def state72 : List Endpoint := [⟨149, true, (340923/1000000)⟩, ⟨145, true, (368161/1000000)⟩, ⟨389, true, (98979/250000)⟩, ⟨378, true, (336521/1000000)⟩, ⟨139, true, (37083/100000)⟩, ⟨138, true, (354551/1000000)⟩, ⟨349, true, (93399/250000)⟩, ⟨347, true, (82299/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 71, [70, 89, 39], ⟨189, true, (40801/100000)⟩⟩, ⟨.polynomial 2, [118, 108, 19, 47, 87], ⟨28, true, (73349/500000)⟩⟩, ⟨.polynomial 72, [119, 7, 74, 108, 89], ⟨123, true, (109849/1000000)⟩⟩, ⟨.polynomial 73, [120, 5, 20, 109, 90], ⟨239, true, (16343/100000)⟩⟩, ⟨.polynomial 74, [119, 5, 116, 105, 83], ⟨45, true, (67003/250000)⟩⟩, ⟨.polynomial 6, [110, 97, 16, 99, 81], ⟨127, true, (143037/1000000)⟩⟩, ⟨.polynomial 76, [23, 108, 114, 2, 94], ⟨379, true, (120143/1000000)⟩⟩, ⟨.polynomial 77, [23, 109, 115, 19, 95], ⟨479, true, (154977/1000000)⟩⟩]
def state73 : List Endpoint := [⟨479, true, (154977/1000000)⟩, ⟨379, true, (120143/1000000)⟩, ⟨127, true, (143037/1000000)⟩, ⟨45, true, (67003/250000)⟩, ⟨239, true, (16343/100000)⟩, ⟨123, true, (109849/1000000)⟩, ⟨28, true, (73349/500000)⟩, ⟨189, true, (40801/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨479, true, (154977/1000000)⟩, ⟨379, true, (120143/1000000)⟩, ⟨127, true, (143037/1000000)⟩, ⟨45, true, (67003/250000)⟩, ⟨239, true, (16343/100000)⟩, ⟨123, true, (109849/1000000)⟩, ⟨28, true, (73349/500000)⟩, ⟨189, true, (40801/100000)⟩, ⟨149, true, (340923/1000000)⟩, ⟨145, true, (368161/1000000)⟩, ⟨378, true, (336521/1000000)⟩, ⟨139, true, (37083/100000)⟩, ⟨349, true, (93399/250000)⟩, ⟨347, true, (82299/250000)⟩, ⟨278, true, (178829/500000)⟩, ⟨129, true, (164509/500000)⟩, ⟨128, true, (197611/500000)⟩, ⟨249, true, (446707/1000000)⟩, ⟨245, true, (68929/200000)⟩, ⟨69, true, (71833/200000)⟩, ⟨18, true, (363157/1000000)⟩, ⟨29, true, (36873/100000)⟩, ⟨24, true, (348211/1000000)⟩, ⟨678, true, (107239/1000000)⟩, ⟨78, true, (93211/250000)⟩, ⟨37, true, (20847/62500)⟩, ⟨27, true, (18273/100000)⟩, ⟨347, false, (250891/500000)⟩, ⟨267, true, (34083/250000)⟩, ⟨126, true, (37627/200000)⟩, ⟨467, true, (33157/250000)⟩, ⟨457, true, (182161/1000000)⟩, ⟨456, true, (31729/200000)⟩, ⟨368, true, (62857/500000)⟩, ⟨236, true, (50237/500000)⟩, ⟨478, true, (132649/1000000)⟩, ⟨78, false, (554039/1000000)⟩, ⟨134, false, (315977/500000)⟩, ⟨269, true, (166111/1000000)⟩, ⟨58, true, (18769/40000)⟩, ⟨136, true, (135837/1000000)⟩, ⟨489, true, (4401/40000)⟩, ⟨589, true, (22737/200000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (98061/1000000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 35, 36, 39, 41, 42, 44, 46, 49, 52, 53, 55, 61, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 79, [35, 34, 10, 77, 72, 28, 27], ⟨268, true, (114199/1000000)⟩⟩, ⟨.polynomial 93, [40, 76, 43, 27, 85, 15, 59], ⟨257, true, (187677/1000000)⟩⟩, ⟨.polynomial 80, [5, 42, 34, 47, 89, 73, 39], ⟨56, true, (102891/500000)⟩⟩, ⟨.polynomial 17, [9, 73, 83, 37, 24, 36, 57], ⟨36, true, (148093/1000000)⟩⟩, ⟨.polynomial 81, [20, 74, 11, 38, 19, 37, 58], ⟨136, true, (16997/125000)⟩⟩, ⟨.polynomial 22, [93, 72, 90, 18, 50, 36, 57], ⟨47, true, (221407/1000000)⟩⟩, ⟨.polynomial 28, [80, 69, 15, 39, 77, 72, 43], ⟨568, true, (21361/125000)⟩⟩, ⟨.polynomial 94, [15, 40, 18, 73, 19, 70, 44], ⟨689, true, (177371/1000000)⟩⟩]
def state74 : List Endpoint := [⟨689, true, (177371/1000000)⟩, ⟨568, true, (21361/125000)⟩, ⟨47, true, (221407/1000000)⟩, ⟨136, true, (16997/125000)⟩, ⟨36, true, (148093/1000000)⟩, ⟨56, true, (102891/500000)⟩, ⟨257, true, (187677/1000000)⟩, ⟨268, true, (114199/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 32, [4, 95, 81], ⟨34, true, (334093/1000000)⟩⟩, ⟨.polynomial 83, [34, 90, 10], ⟨39, true, (109339/200000)⟩⟩, ⟨.polynomial 33, [4, 91, 10], ⟨49, true, (58673/125000)⟩⟩, ⟨.polynomial 84, [8, 93, 4], ⟨58, true, (46967/100000)⟩⟩, ⟨.polynomial 38, [10, 14, 77], ⟨125, true, (211857/500000)⟩⟩, ⟨.polynomial 86, [42, 12, 76], ⟨128, true, (197667/500000)⟩⟩, ⟨.polynomial 39, [16, 89, 76], ⟨129, true, (329037/1000000)⟩⟩, ⟨.polynomial 87, [43, 14, 38], ⟨278, true, (35777/100000)⟩⟩]
def state75 : List Endpoint := [⟨278, true, (35777/100000)⟩, ⟨129, true, (329037/1000000)⟩, ⟨128, true, (197667/500000)⟩, ⟨125, true, (211857/500000)⟩, ⟨58, true, (46967/100000)⟩, ⟨49, true, (58673/125000)⟩, ⟨39, true, (109339/200000)⟩, ⟨34, true, (334093/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 40, [15, 54, 8], ⟨289, true, (457681/1000000)⟩⟩, ⟨.polynomial 44, [84, 17, 79], ⟨149, true, (340977/1000000)⟩⟩, ⟨.polynomial 47, [37, 79], ⟨269, true, (166183/1000000)⟩⟩, ⟨.polynomial 48, [29, 55], ⟨38, true, (154267/1000000)⟩⟩, ⟨.polynomial 51, [29], ⟨134, false, (631839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [82, 96, 102, 47, 17, 55, 91], ⟨367, true, (20717/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [83, 97, 103, 48, 12, 26], ⟨379, true, (120149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [84, 98, 104, 49, 109, 69, 64], ⟨478, true, (33163/250000)⟩⟩]
def state76 : List Endpoint := [⟨478, true, (33163/250000)⟩, ⟨379, true, (120149/1000000)⟩, ⟨367, true, (20717/200000)⟩, ⟨134, false, (631839/1000000)⟩, ⟨38, true, (154267/1000000)⟩, ⟨269, true, (166183/1000000)⟩, ⟨149, true, (340977/1000000)⟩, ⟨289, true, (457681/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [85, 99, 105, 50, 13, 41], ⟨479, true, (154997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [86, 100, 106, 51, 105, 8], ⟨789, true, (97429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [84, 18, 45, 108, 116, 105, 30], ⟨236, true, (50243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [85, 1, 108, 51, 117, 106, 31], ⟨237, true, (61507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [72, 58, 56, 105, 107, 100, 38], ⟨368, true, (15717/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [86, 22, 28, 105, 104, 93, 3], ⟨679, true, (104481/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [86, 93, 29, 59, 48, 39, 99], ⟨456, true, (158717/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [86, 93, 106, 33, 49, 40, 99], ⟨457, true, (18221/100000)⟩⟩]
def state77 : List Endpoint := [⟨457, true, (18221/100000)⟩, ⟨456, true, (158717/1000000)⟩, ⟨679, true, (104481/1000000)⟩, ⟨368, true, (15717/125000)⟩, ⟨237, true, (61507/500000)⟩, ⟨236, true, (50243/500000)⟩, ⟨789, true, (97429/500000)⟩, ⟨479, true, (154997/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨457, true, (18221/100000)⟩, ⟨456, true, (158717/1000000)⟩, ⟨679, true, (104481/1000000)⟩, ⟨368, true, (15717/125000)⟩, ⟨237, true, (61507/500000)⟩, ⟨236, true, (50243/500000)⟩, ⟨789, true, (97429/500000)⟩, ⟨479, true, (154997/1000000)⟩, ⟨478, true, (33163/250000)⟩, ⟨379, true, (120149/1000000)⟩, ⟨367, true, (20717/200000)⟩, ⟨134, false, (631839/1000000)⟩, ⟨38, true, (154267/1000000)⟩, ⟨269, true, (166183/1000000)⟩, ⟨149, true, (340977/1000000)⟩, ⟨278, true, (35777/100000)⟩, ⟨129, true, (329037/1000000)⟩, ⟨128, true, (197667/500000)⟩, ⟨125, true, (211857/500000)⟩, ⟨58, true, (46967/100000)⟩, ⟨39, true, (109339/200000)⟩, ⟨34, true, (334093/1000000)⟩, ⟨689, true, (177371/1000000)⟩, ⟨47, true, (221407/1000000)⟩, ⟨136, true, (16997/125000)⟩, ⟨257, true, (187677/1000000)⟩, ⟨268, true, (114199/1000000)⟩, ⟨123, true, (109849/1000000)⟩, ⟨349, true, (93399/250000)⟩, ⟨347, true, (82299/250000)⟩, ⟨69, true, (71833/200000)⟩, ⟨18, true, (363157/1000000)⟩, ⟨29, true, (36873/100000)⟩, ⟨24, true, (348211/1000000)⟩, ⟨27, true, (18273/100000)⟩, ⟨347, false, (250891/500000)⟩, ⟨467, true, (33157/250000)⟩, ⟨489, true, (4401/40000)⟩, ⟨589, true, (22737/200000)⟩, ⟨178, true, (120229/1000000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 30, 31, 37, 44, 45, 51, 52, 53, 54, 58, 59, 62, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [35, 36, 10, 66, 83, 33, 34], ⟨26, true, (81157/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [47, 58, 4, 25, 30, 62, 9], ⟨467, true, (132649/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [48, 59, 5, 26, 30, 16, 39], ⟨469, true, (37527/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [48, 25, 66, 6, 44, 34, 79], ⟨16, true, (7089/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [49, 26, 67, 7, 31, 21, 20], ⟨126, true, (188269/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [50, 27, 68, 8, 9, 20, 73], ⟨267, true, (136401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [50, 65, 67, 6, 77, 24], ⟨127, true, (8943/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 66, 68, 7, 55, 18], ⟨347, false, (100341/200000)⟩⟩]
def state78 : List Endpoint := [⟨347, false, (100341/200000)⟩, ⟨127, true, (8943/62500)⟩, ⟨267, true, (136401/1000000)⟩, ⟨126, true, (188269/1000000)⟩, ⟨16, true, (7089/40000)⟩, ⟨469, true, (37527/200000)⟩, ⟨467, true, (132649/1000000)⟩, ⟨26, true, (81157/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [51, 64, 15, 69, 41, 90, 40], ⟨27, true, (182789/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [52, 65, 16, 70, 30, 50, 29], ⟨37, true, (333587/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 66, 17, 71, 90, 6, 40], ⟨67, true, (161751/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [54, 67, 18, 72, 71, 68, 33], ⟨678, true, (26817/250000)⟩⟩, ⟨.polynomial 53, [11, 92, 82], ⟨24, true, (174157/500000)⟩⟩, ⟨.polynomial 54, [4, 87, 81], ⟨29, true, (368789/1000000)⟩⟩, ⟨.polynomial 0, [4, 88, 23], ⟨39, true, (34171/62500)⟩⟩, ⟨.polynomial 55, [38, 89, 22], ⟨49, true, (117351/250000)⟩⟩]
def state79 : List Endpoint := [⟨49, true, (117351/250000)⟩, ⟨39, true, (34171/62500)⟩, ⟨29, true, (368789/1000000)⟩, ⟨24, true, (174157/500000)⟩, ⟨678, true, (26817/250000)⟩, ⟨67, true, (161751/1000000)⟩, ⟨37, true, (333587/1000000)⟩, ⟨27, true, (182789/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 56, [12, 91, 73], ⟨18, true, (14529/40000)⟩⟩, ⟨.polynomial 57, [6, 91, 19], ⟨69, true, (5613/15625)⟩⟩, ⟨.polynomial 58, [88, 87, 19], ⟨245, true, (344717/1000000)⟩⟩, ⟨.polynomial 59, [89, 32, 16], ⟨249, true, (223409/500000)⟩⟩, ⟨.polynomial 60, [45, 13, 79], ⟨125, true, (84753/200000)⟩⟩, ⟨.polynomial 61, [16, 47, 78], ⟨128, true, (98867/250000)⟩⟩, ⟨.polynomial 62, [15, 90, 78], ⟨129, true, (5142/15625)⟩⟩, ⟨.polynomial 90, [17, 49, 11], ⟨278, true, (89467/250000)⟩⟩]
def state80 : List Endpoint := [⟨278, true, (89467/250000)⟩, ⟨129, true, (5142/15625)⟩, ⟨128, true, (98867/250000)⟩, ⟨125, true, (84753/200000)⟩, ⟨249, true, (223409/500000)⟩, ⟨245, true, (344717/1000000)⟩, ⟨69, true, (5613/15625)⟩, ⟨18, true, (14529/40000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 63, [90, 34, 22], ⟨347, true, (164617/500000)⟩⟩, ⟨.polynomial 64, [91, 88, 22], ⟨349, true, (74727/200000)⟩⟩, ⟨.polynomial 91, [68, 35, 82], ⟨139, true, (370871/1000000)⟩⟩, ⟨.polynomial 66, [37, 30, 15], ⟨378, true, (336589/1000000)⟩⟩, ⟨.polynomial 67, [31, 91, 50], ⟨389, true, (396107/1000000)⟩⟩, ⟨.polynomial 68, [29, 90, 88], ⟨145, true, (36821/100000)⟩⟩, ⟨.polynomial 69, [91, 37, 86], ⟨149, true, (340997/1000000)⟩⟩, ⟨.polynomial 71, [70, 87, 37], ⟨189, true, (408087/1000000)⟩⟩]
def state81 : List Endpoint := [⟨189, true, (408087/1000000)⟩, ⟨149, true, (340997/1000000)⟩, ⟨145, true, (36821/100000)⟩, ⟨389, true, (396107/1000000)⟩, ⟨378, true, (336589/1000000)⟩, ⟨139, true, (370871/1000000)⟩, ⟨349, true, (74727/200000)⟩, ⟨347, true, (164617/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨189, true, (408087/1000000)⟩, ⟨149, true, (340997/1000000)⟩, ⟨145, true, (36821/100000)⟩, ⟨389, true, (396107/1000000)⟩, ⟨378, true, (336589/1000000)⟩, ⟨139, true, (370871/1000000)⟩, ⟨349, true, (74727/200000)⟩, ⟨347, true, (164617/500000)⟩, ⟨278, true, (89467/250000)⟩, ⟨129, true, (5142/15625)⟩, ⟨128, true, (98867/250000)⟩, ⟨125, true, (84753/200000)⟩, ⟨249, true, (223409/500000)⟩, ⟨245, true, (344717/1000000)⟩, ⟨69, true, (5613/15625)⟩, ⟨18, true, (14529/40000)⟩, ⟨49, true, (117351/250000)⟩, ⟨39, true, (34171/62500)⟩, ⟨29, true, (368789/1000000)⟩, ⟨24, true, (174157/500000)⟩, ⟨37, true, (333587/1000000)⟩, ⟨27, true, (182789/1000000)⟩, ⟨347, false, (100341/200000)⟩, ⟨267, true, (136401/1000000)⟩, ⟨467, true, (132649/1000000)⟩, ⟨457, true, (18221/100000)⟩, ⟨368, true, (15717/125000)⟩, ⟨236, true, (50243/500000)⟩, ⟨478, true, (33163/250000)⟩, ⟨134, false, (631839/1000000)⟩, ⟨38, true, (154267/1000000)⟩, ⟨269, true, (166183/1000000)⟩, ⟨58, true, (46967/100000)⟩, ⟨489, true, (4401/40000)⟩, ⟨589, true, (22737/200000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨39, false, (51718117383/62500000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (66307/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 30, 32, 35, 37, 40, 43, 44, 45, 51, 69, 70, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 2, [76, 66, 18, 30, 46], ⟨28, true, (146749/1000000)⟩⟩, ⟨.polynomial 73, [77, 4, 18, 66, 48], ⟨239, true, (163477/1000000)⟩⟩, ⟨.polynomial 6, [66, 54, 13, 56, 40], ⟨127, true, (17887/125000)⟩⟩, ⟨.polynomial 76, [20, 64, 70, 1, 51], ⟨379, true, (30041/250000)⟩⟩, ⟨.polynomial 77, [20, 65, 71, 16, 52], ⟨479, true, (155019/1000000)⟩⟩, ⟨.polynomial 79, [33, 32, 9, 68, 63, 28, 27], ⟨268, true, (22849/200000)⟩⟩, ⟨.polynomial 93, [38, 67, 40, 27, 76, 14, 51], ⟨257, true, (187799/1000000)⟩⟩, ⟨.polynomial 17, [6, 63, 73, 34, 25, 33, 49], ⟨36, true, (74063/500000)⟩⟩]
def state82 : List Endpoint := [⟨36, true, (74063/500000)⟩, ⟨257, true, (187799/1000000)⟩, ⟨268, true, (22849/200000)⟩, ⟨479, true, (155019/1000000)⟩, ⟨379, true, (30041/250000)⟩, ⟨127, true, (17887/125000)⟩, ⟨239, true, (163477/1000000)⟩, ⟨28, true, (146749/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 81, [18, 64, 8, 35, 17, 34, 50], ⟨136, true, (27207/200000)⟩⟩, ⟨.polynomial 22, [83, 63, 80, 16, 45, 34, 50], ⟨47, true, (44287/200000)⟩⟩, ⟨.polynomial 28, [70, 60, 12, 36, 67, 63, 39], ⟨568, true, (170941/1000000)⟩⟩, ⟨.polynomial 94, [12, 37, 16, 64, 17, 61, 40], ⟨689, true, (177441/1000000)⟩⟩, ⟨.polynomial 32, [4, 85, 71], ⟨34, true, (167063/500000)⟩⟩, ⟨.polynomial 83, [33, 80, 9], ⟨39, true, (546751/1000000)⟩⟩, ⟨.polynomial 33, [4, 81, 9], ⟨49, true, (234727/500000)⟩⟩, ⟨.polynomial 38, [8, 12, 67], ⟨125, true, (84779/200000)⟩⟩]
def state83 : List Endpoint := [⟨125, true, (84779/200000)⟩, ⟨49, true, (234727/500000)⟩, ⟨39, true, (546751/1000000)⟩, ⟨34, true, (167063/500000)⟩, ⟨689, true, (177441/1000000)⟩, ⟨568, true, (170941/1000000)⟩, ⟨47, true, (44287/200000)⟩, ⟨136, true, (27207/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨125, true, (84779/200000)⟩, ⟨49, true, (234727/500000)⟩, ⟨39, true, (546751/1000000)⟩, ⟨34, true, (167063/500000)⟩, ⟨689, true, (177441/1000000)⟩, ⟨568, true, (170941/1000000)⟩, ⟨47, true, (44287/200000)⟩, ⟨136, true, (27207/200000)⟩, ⟨257, true, (187799/1000000)⟩, ⟨268, true, (22849/200000)⟩, ⟨479, true, (155019/1000000)⟩, ⟨127, true, (17887/125000)⟩, ⟨239, true, (163477/1000000)⟩, ⟨145, true, (36821/100000)⟩, ⟨378, true, (336589/1000000)⟩, ⟨349, true, (74727/200000)⟩, ⟨249, true, (223409/500000)⟩, ⟨245, true, (344717/1000000)⟩, ⟨69, true, (5613/15625)⟩, ⟨18, true, (14529/40000)⟩, ⟨29, true, (368789/1000000)⟩, ⟨24, true, (174157/500000)⟩, ⟨27, true, (182789/1000000)⟩, ⟨267, true, (136401/1000000)⟩, ⟨467, true, (132649/1000000)⟩, ⟨269, true, (166183/1000000)⟩, ⟨489, true, (4401/40000)⟩, ⟨247, false, (138361/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨258, false, (412533105101/500000000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 18, 20, 22, 28, 29, 30, 31, 34, 35, 37, 39, 40, 47, 49, 51, 52, 53, 54, 55, 56, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 40, [9, 25, 4], ⟨289, true, (457869/1000000)⟩⟩, ⟨.polynomial 44, [43, 11, 38], ⟨149, true, (341019/1000000)⟩⟩, ⟨.polynomial 47, [20, 38], ⟨269, true, (83107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [39, 49, 55, 25, 5, 15], ⟨379, true, (60083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [40, 50, 56, 26, 5, 20], ⟨479, true, (38757/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [41, 51, 57, 27, 56, 4], ⟨789, true, (194889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [33, 30, 29, 54, 56, 51, 20], ⟨368, true, (25149/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [41, 12, 16, 54, 53, 46, 1], ⟨679, true, (26121/250000)⟩⟩]
def state84 : List Endpoint := [⟨679, true, (26121/250000)⟩, ⟨368, true, (25149/200000)⟩, ⟨789, true, (194889/1000000)⟩, ⟨479, true, (38757/250000)⟩, ⟨379, true, (60083/500000)⟩, ⟨269, true, (83107/500000)⟩, ⟨149, true, (341019/1000000)⟩, ⟨289, true, (457869/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [41, 45, 54, 19, 25, 21, 51], ⟨457, true, (18223/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [41, 47, 2, 16, 24, 7, 35], ⟨469, true, (187651/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [41, 14, 54, 3, 38, 29, 64], ⟨16, true, (177253/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [41, 51, 53, 2, 60, 11], ⟨127, true, (143117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [41, 49, 7, 54, 33, 70, 32], ⟨27, true, (5713/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 50, 8, 55, 16, 41, 15], ⟨37, true, (166801/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 51, 9, 56, 71, 3, 32], ⟨67, true, (6471/40000)⟩⟩, ⟨.polynomial 54, [2, 67, 61], ⟨29, true, (23051/62500)⟩⟩]
def state85 : List Endpoint := [⟨29, true, (23051/62500)⟩, ⟨67, true, (6471/40000)⟩, ⟨37, true, (166801/500000)⟩, ⟨27, true, (5713/31250)⟩, ⟨127, true, (143117/1000000)⟩, ⟨16, true, (177253/1000000)⟩, ⟨469, true, (187651/1000000)⟩, ⟨457, true, (18223/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨29, true, (23051/62500)⟩, ⟨67, true, (6471/40000)⟩, ⟨37, true, (166801/500000)⟩, ⟨127, true, (143117/1000000)⟩, ⟨16, true, (177253/1000000)⟩, ⟨469, true, (187651/1000000)⟩, ⟨457, true, (18223/100000)⟩, ⟨679, true, (26121/250000)⟩, ⟨368, true, (25149/200000)⟩, ⟨479, true, (38757/250000)⟩, ⟨379, true, (60083/500000)⟩, ⟨269, true, (83107/500000)⟩, ⟨689, true, (177441/1000000)⟩, ⟨47, true, (44287/200000)⟩, ⟨257, true, (187799/1000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨38, false, (268185583393/500000000000)⟩, ⟨29, false, (549663231513/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 20, 22, 24, 46, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 0, [2, 31, 10], ⟨39, true, (34173/62500)⟩⟩, ⟨.polynomial 55, [14, 32, 10], ⟨49, true, (469463/1000000)⟩⟩, ⟨.polynomial 56, [6, 34, 21], ⟨18, true, (363253/1000000)⟩⟩, ⟨.polynomial 57, [4, 34, 10], ⟨69, true, (359259/1000000)⟩⟩, ⟨.polynomial 59, [31, 15, 9], ⟨249, true, (89373/200000)⟩⟩, ⟨.polynomial 60, [19, 8, 25], ⟨125, true, (105979/250000)⟩⟩, ⟨.polynomial 67, [14, 29, 18], ⟨389, true, (198093/500000)⟩⟩, ⟨.polynomial 68, [13, 29, 27], ⟨145, true, (36823/100000)⟩⟩]
def state86 : List Endpoint := [⟨145, true, (36823/100000)⟩, ⟨389, true, (198093/500000)⟩, ⟨125, true, (105979/250000)⟩, ⟨249, true, (89373/200000)⟩, ⟨69, true, (359259/1000000)⟩, ⟨18, true, (363253/1000000)⟩, ⟨49, true, (469463/1000000)⟩, ⟨39, true, (34173/62500)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 73, [45, 1, 7, 37, 24], ⟨239, true, (20437/125000)⟩⟩, ⟨.polynomial 6, [37, 29, 3, 31, 24], ⟨127, true, (143121/1000000)⟩⟩, ⟨.polynomial 76, [9, 35, 41, 1, 27], ⟨379, true, (30043/250000)⟩⟩, ⟨.polynomial 77, [9, 36, 42, 6, 28], ⟨479, true, (155037/1000000)⟩⟩, ⟨.polynomial 83, [14, 43, 1], ⟨39, true, (273387/500000)⟩⟩, ⟨.polynomial 39, [3, 38, 31], ⟨129, true, (329121/1000000)⟩⟩, ⟨.polynomial 44, [36, 2, 32], ⟨149, true, (341037/1000000)⟩⟩, ⟨.polynomial 51, [7], ⟨134, false, (63177/100000)⟩⟩]
def state87 : List Endpoint := [⟨134, false, (63177/100000)⟩, ⟨149, true, (341037/1000000)⟩, ⟨129, true, (329121/1000000)⟩, ⟨39, true, (273387/500000)⟩, ⟨479, true, (155037/1000000)⟩, ⟨379, true, (30043/250000)⟩, ⟨127, true, (143121/1000000)⟩, ⟨239, true, (20437/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-23051/62500),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-273387/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-363253/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((63177/100000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-359259/1000000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-329121/1000000),[])]
def factor30 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-341037/1000000),[])]
namespace CoordinateRelation31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (23051/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((23051/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (273387/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((273387/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (363253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((363253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (63177/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((63177/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (359259/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((359259/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (329121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((329121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (341037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((341037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation31.terms (by simpa [CoordinateRelation31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((3951/25000),(86397/200000)), ((250071/1000000),(488423/1000000)), ((70549/125000),(836591/1000000)), ((248023/500000),(363581/500000)), ((70549/125000),(836591/1000000)), ((32087/62500),(849469/1000000)), ((442423/1000000),(83677/100000)), ((24633/100000),(145417/250000)), ((99881/500000),(12997/31250)), ((295641/500000),(407437/500000)), ((81589/100000),1), ((3951/25000),(14199/31250)), ((87013/500000),(512573/1000000)), ((210883/250000),1)]

def box0 : Box := [((125107/1000000),(29029/62500)), ((106493/500000),(549831/1000000)), ((109057/200000),(864083/1000000)), ((42467/100000),(751361/1000000)), ((26547/50000),(433693/500000)), ((12209/25000),(874893/1000000)), ((365807/1000000),(847353/1000000)), ((3291/15625),(132417/200000)), ((6617/40000),(281923/500000)), ((2711/5000),(857021/1000000)), ((793233/1000000),1), ((71057/500000),(109471/200000)), ((62013/500000),(54849/100000)), ((819101/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(106493/500000)⟩, ⟨1,2,true,(109057/200000)⟩, ⟨2,11,false,(109471/200000)⟩, ⟨3,5,true,(12209/25000)⟩, ⟨4,11,true,(71057/500000)⟩, ⟨5,2,false,(864083/1000000)⟩, ⟨6,3,false,(751361/1000000)⟩, ⟨7,6,false,(847353/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125107/1000000),(29029/62500)), ((106493/500000),(549831/1000000)), ((109057/200000),(864083/1000000)), ((42467/100000),(751361/1000000)), ((26547/50000),(433693/500000)), ((12209/25000),(874893/1000000)), ((424697/1000000),(847353/1000000)), ((28041/125000),(76821/125000)), ((82943/500000),(4561/10000)), ((68181/125000),(856549/1000000)), ((793233/1000000),1), ((71057/500000),(109471/200000)), ((62013/500000),(54849/100000)), ((819101/1000000),1)]
def cutGroup1 : List Cut := [⟨8,9,false,(856549/1000000)⟩, ⟨9,9,true,(68181/125000)⟩, ⟨10,7,false,(76821/125000)⟩, ⟨11,7,true,(28041/125000)⟩, ⟨12,8,true,(82943/500000)⟩, ⟨13,6,true,(377311/1000000)⟩, ⟨14,8,false,(4561/10000)⟩, ⟨15,6,true,(424697/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((28567/200000),(29029/62500)), ((106493/500000),(549831/1000000)), ((109057/200000),(211793/250000)), ((42467/100000),(751361/1000000)), ((26547/50000),(211793/250000)), ((12209/25000),(217849/250000)), ((424697/1000000),(847353/1000000)), ((28041/125000),(76821/125000)), ((82943/500000),(4561/10000)), ((68181/125000),(856549/1000000)), ((793233/1000000),1), ((28567/200000),(273419/500000)), ((3989/31250),(54849/100000)), ((819101/1000000),1)]
def cutGroup2 : List Cut := [⟨16,4,false,(864083/1000000)⟩, ⟨17,0,true,(28567/200000)⟩, ⟨18,11,true,(28567/200000)⟩, ⟨19,2,false,(211793/250000)⟩, ⟨19,11,false,(273419/500000)⟩, ⟨20,4,false,(211793/250000)⟩, ⟨21,5,false,(217849/250000)⟩, ⟨22,12,true,(3989/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((36661/250000),(7041/15625)), ((110719/500000),(504899/1000000)), ((272683/500000),(211793/250000)), ((14771/31250),(751361/1000000)), ((542971/1000000),(211793/250000)), ((12209/25000),(217849/250000)), ((424697/1000000),(847353/1000000)), ((28041/125000),(76821/125000)), ((82943/500000),(4561/10000)), ((68181/125000),(856549/1000000)), ((793233/1000000),1), ((28567/200000),(472361/1000000)), ((3989/31250),(54849/100000)), ((819101/1000000),1)]
def cutGroup3 : List Cut := [⟨23,1,false,(504899/1000000)⟩, ⟨23,3,true,(14771/31250)⟩, ⟨24,0,false,(7041/15625)⟩, ⟨24,4,true,(542971/1000000)⟩, ⟨25,0,true,(36661/250000)⟩, ⟨0,1,true,(110719/500000)⟩, ⟨1,2,true,(272683/500000)⟩, ⟨2,11,false,(472361/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((36661/250000),(7041/15625)), ((110719/500000),(504899/1000000)), ((272683/500000),(105713/125000)), ((14771/31250),(751361/1000000)), ((542971/1000000),(211793/250000)), ((509897/1000000),(217849/250000)), ((424697/1000000),(847353/1000000)), ((28041/125000),(76821/125000)), ((82943/500000),(4561/10000)), ((68181/125000),(856549/1000000)), ((810811/1000000),1), ((1189/8000),(472361/1000000)), ((80083/500000),(130057/250000)), ((419277/500000),1)]
def cutGroup4 : List Cut := [⟨26,10,true,(810811/1000000)⟩, ⟨26,13,true,(419277/500000)⟩, ⟨3,5,true,(509897/1000000)⟩, ⟨27,12,false,(130057/250000)⟩, ⟨28,12,true,(128319/1000000)⟩, ⟨4,11,true,(1189/8000)⟩, ⟨29,12,true,(80083/500000)⟩, ⟨5,2,false,(105713/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((36661/250000),(7041/15625)), ((110719/500000),(504899/1000000)), ((272683/500000),(105713/125000)), ((14771/31250),(91671/125000)), ((542971/1000000),(211793/250000)), ((509897/1000000),(860963/1000000)), ((424697/1000000),(210239/250000)), ((48097/200000),(2977/5000)), ((47857/250000),(4561/10000)), ((292959/500000),(826041/1000000)), ((810811/1000000),1), ((1189/8000),(472361/1000000)), ((80083/500000),(130057/250000)), ((419277/500000),1)]
def cutGroup5 : List Cut := [⟨6,3,false,(91671/125000)⟩, ⟨30,5,false,(860963/1000000)⟩, ⟨7,6,false,(210239/250000)⟩, ⟨8,9,false,(826041/1000000)⟩, ⟨9,9,true,(292959/500000)⟩, ⟨10,7,false,(2977/5000)⟩, ⟨11,7,true,(48097/200000)⟩, ⟨12,8,true,(47857/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((74487/500000),(7041/15625)), ((110719/500000),(30797/62500)), ((272683/500000),(840861/1000000)), ((14771/31250),(91671/125000)), ((542971/1000000),(840861/1000000)), ((509897/1000000),(860963/1000000)), ((27413/62500),(210239/250000)), ((48097/200000),(2977/5000)), ((47857/250000),(212281/500000)), ((292959/500000),(826041/1000000)), ((810811/1000000),1), ((74487/500000),(472361/1000000)), ((80083/500000),(130057/250000)), ((419277/500000),1)]
def cutGroup6 : List Cut := [⟨14,8,false,(212281/500000)⟩, ⟨15,6,true,(27413/62500)⟩, ⟨16,4,false,(105713/125000)⟩, ⟨17,0,true,(74487/500000)⟩, ⟨18,11,true,(74487/500000)⟩, ⟨19,2,false,(840861/1000000)⟩, ⟨20,4,false,(840861/1000000)⟩, ⟨23,1,false,(30797/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((150139/1000000),(21977/50000)), ((250071/1000000),(30797/62500)), ((110753/200000),(840861/1000000)), ((477803/1000000),(91671/125000)), ((110753/200000),(840861/1000000)), ((509897/1000000),(860963/1000000)), ((27413/62500),(210239/250000)), ((48097/200000),(2977/5000)), ((47857/250000),(212281/500000)), ((292959/500000),(826041/1000000)), ((81589/100000),1), ((74487/500000),(14199/31250)), ((80083/500000),(130057/250000)), ((419277/500000),1)]
def cutGroup7 : List Cut := [⟨23,3,true,(477803/1000000)⟩, ⟨24,0,false,(21977/50000)⟩, ⟨24,4,true,(110753/200000)⟩, ⟨31,2,true,(110753/200000)⟩, ⟨25,0,true,(150139/1000000)⟩, ⟨0,1,true,(250071/1000000)⟩, ⟨2,11,false,(14199/31250)⟩, ⟨26,10,true,(81589/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((150139/1000000),(21977/50000)), ((250071/1000000),(30797/62500)), ((110753/200000),(838529/1000000)), ((477803/1000000),(363581/500000)), ((110753/200000),(840861/1000000)), ((32087/62500),(849469/1000000)), ((27413/62500),(210239/250000)), ((48097/200000),(2977/5000)), ((47857/250000),(212281/500000)), ((292959/500000),(826041/1000000)), ((81589/100000),1), ((19677/125000),(14199/31250)), ((87013/500000),(512573/1000000)), ((210883/250000),1)]
def cutGroup8 : List Cut := [⟨26,13,true,(210883/250000)⟩, ⟨3,5,true,(32087/62500)⟩, ⟨27,12,false,(512573/1000000)⟩, ⟨4,11,true,(19677/125000)⟩, ⟨29,12,true,(87013/500000)⟩, ⟨5,2,false,(838529/1000000)⟩, ⟨6,3,false,(363581/500000)⟩, ⟨30,5,false,(849469/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((150139/1000000),(21977/50000)), ((250071/1000000),(30797/62500)), ((110753/200000),(838529/1000000)), ((477803/1000000),(363581/500000)), ((110753/200000),(840861/1000000)), ((32087/62500),(849469/1000000)), ((442423/1000000),(83677/100000)), ((24633/100000),(293607/500000)), ((99881/500000),(12997/31250)), ((295641/500000),(407437/500000)), ((81589/100000),1), ((19677/125000),(14199/31250)), ((87013/500000),(512573/1000000)), ((210883/250000),1)]
def cutGroup9 : List Cut := [⟨7,6,false,(83677/100000)⟩, ⟨8,9,false,(407437/500000)⟩, ⟨9,9,true,(295641/500000)⟩, ⟨10,7,false,(293607/500000)⟩, ⟨11,7,true,(24633/100000)⟩, ⟨12,8,true,(99881/500000)⟩, ⟨14,8,false,(12997/31250)⟩, ⟨15,6,true,(442423/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3951/25000),(21977/50000)), ((250071/1000000),(488423/1000000)), ((110753/200000),(836591/1000000)), ((248023/500000),(363581/500000)), ((110753/200000),(836591/1000000)), ((32087/62500),(849469/1000000)), ((442423/1000000),(83677/100000)), ((24633/100000),(145417/250000)), ((99881/500000),(12997/31250)), ((295641/500000),(407437/500000)), ((81589/100000),1), ((3951/25000),(14199/31250)), ((87013/500000),(512573/1000000)), ((210883/250000),1)]
def cutGroup10 : List Cut := [⟨32,7,false,(145417/250000)⟩, ⟨16,4,false,(838529/1000000)⟩, ⟨17,0,true,(3951/25000)⟩, ⟨18,11,true,(3951/25000)⟩, ⟨19,2,false,(836591/1000000)⟩, ⟨20,4,false,(836591/1000000)⟩, ⟨23,1,false,(488423/1000000)⟩, ⟨23,3,true,(248023/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,0,false,(86397/200000)⟩, ⟨24,4,true,(70549/125000)⟩, ⟨31,2,true,(70549/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-716055951/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-88100069997/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1141615781/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5383572017/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-60329825049/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40354007879/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-10009674761/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-8123766359/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-43587157277/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((300236411/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-102543122727/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-18561/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((437543939/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((7547306977/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31894655791/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht15 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨189, false, (83593980087/125000000000)⟩, ⟨169, false, (272033873343/500000000000)⟩, ⟨158, false, (97986535629/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨378, false, (32540114827/62500000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨349, false, (179866830323/250000000000)⟩, ⟨134, false, (97554988457/125000000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨125, false, (98022615349/125000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨245, false, (297005662617/500000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨19, false, (354407836817/1000000000000)⟩, ⟨18, false, (691429/1000000)⟩, ⟨58, false, (21049/25000)⟩, ⟨15, false, (578443278539/1000000000000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨48, false, (284561/500000)⟩, ⟨45, false, (40699507353/62500000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨34, false, (678927421607/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨12, false, (337709826467/1000000000000)⟩, ⟨25, false, (15970658837/25000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (1893055243/15625000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15265045197/50000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (25715055427/62500000000)⟩, ⟨249, true, (25873162979/62500000000)⟩, ⟨247, true, (40354007879/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (54880175819/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (321072578393/1000000000000)⟩, ⟨38, true, (24654464031/200000000000)⟩, ⟨37, true, (88100069997/500000000000)⟩, ⟨35, true, (70549/125000)⟩, ⟨34, true, (21800492647/62500000000)⟩, ⟨27, true, (126129747657/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (83593980087/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((83593980087/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (272033873343/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((272033873343/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (97986535629/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((97986535629/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (247749545629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((247749545629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (250559753743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((250559753743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (9577778417/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((9577778417/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (32540114827/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((32540114827/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (78309644551/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((78309644551/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (54451/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((54451/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (836591/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((836591/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (179866830323/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((179866830323/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (97554988457/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((97554988457/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (54451/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((54451/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (4903008841/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((4903008841/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (10178753527/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((10178753527/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (17506342729/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((17506342729/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (98022615349/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((98022615349/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (80522603429/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((80522603429/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (297005662617/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((297005662617/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (21049/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((21049/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (354407836817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((354407836817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (691429/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((691429/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (21049/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((21049/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (578443278539/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((578443278539/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (195784541961/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((195784541961/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (284561/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((284561/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (40699507353/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((40699507353/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (9817289941/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((9817289941/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (450710416353/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((450710416353/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (678927421607/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((678927421607/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1995421751/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1995421751/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (442917372009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((442917372009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (337709826467/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((337709826467/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (15970658837/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((15970658837/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (576156235871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((576156235871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (1893055243/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-1893055243/15625000000))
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (70549/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-70549/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (15265045197/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-15265045197/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (249440246257/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-249440246257/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (163409/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-163409/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (25715055427/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-25715055427/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (25873162979/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-25873162979/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (40354007879/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40354007879/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (252459907321/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-252459907321/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (54880175819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-54880175819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (321072578393/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-321072578393/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (24654464031/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-24654464031/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (88100069997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-88100069997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (70549/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-70549/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21800492647/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21800492647/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (126129747657/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-126129747657/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,8,9⟩
def clause : Clause := [[(-1,[45, 89]), (-1,[48, 59]), (1,[49, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(1,[58, 269]), (-1,[589, 26]), (-1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 4 1 6 8
def clause : Clause := [[(1,[146, 378]), (-1,[168, 347]), (-1,[468, 137]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (-1,[46, 239]), (1,[26, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 5 0 1 6 8
def clause : Clause := [[(-1,[16, 458]), (-1,[168, 45]), (-1,[68, 145]), (1,[18, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 2 7 9
def clause : Clause := [[(1,[27, 689]), (-1,[279, 68]), (-1,[79, 268]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 0 4 5 6
def clause : Clause := [[(-1,[45, 679]), (-1,[456, 79]), (1,[56, 479]), (-1,[46, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,7,5,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (1,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (0,3,4,7,1) true (522729/250000)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,0,3,5,8⟩
def clause : Clause := [[(-1,[39, 589]), (-1,[59, 389]), (1,[89, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 7 0 4 5 6
def clause : Clause := [[(-1,[45, 367]), (-1,[456, 37]), (1,[56, 347]), (-1,[46, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 6 2 3 7 8
def clause : Clause := [[(-1,[237, 468]), (-1,[378, 246]), (1,[278, 346]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(-1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,0,2,5,8⟩
def clause : Clause := [[(-1,[29, 589]), (-1,[59, 289]), (1,[89, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(1,[36]), (1,[67]), (-1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C141

namespace C142
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 4 1 0 3 6 7
def clause : Clause := [[(-1,[36, 147]), (-1,[367, 14]), (1,[67, 134]), (-1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(1,[36]), (1,[69]), (-1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(1,[27, 179]), (-1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (-1,[17, 367]), (1,[67, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨9,0,5,7,8⟩
def clause : Clause := [[(-1,[59, 789]), (-1,[79, 589]), (1,[89, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (-1,[589, 46]), (1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 0 8 3 4 1 7
def clause : Clause := [[(1,[134, 78]), (-1,[147, 38]), (-1,[137, 48]), (-1,[347, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(1,[136, 78]), (-1,[167, 38]), (-1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 6 7 0 4 8 9
def clause : Clause := [[(-1,[48, 679]), (-1,[489, 67]), (1,[89, 467]), (-1,[49, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(-1,[23]), (-1,[39]), (1,[29]), (1,[239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.affine (0,3,8,9)
def clause : Clause := [[(1,[38]), (1,[89]), (-1,[39]), (-1,[389])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨4,5,1,6,8⟩
def clause : Clause := [[(-1,[145, 468]), (1,[456, 148]), (-1,[458, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (-1,[246, 369]), (1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(1,[47, 578]), (-1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(1,[457, 179]), (-1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 0 7 4 1 6 8
def clause : Clause := [[(1,[146, 78]), (-1,[168, 47]), (-1,[468, 17]), (-1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 0 8 4 1 7 9
def clause : Clause := [[(-1,[147, 89]), (-1,[179, 48]), (-1,[479, 18]), (1,[149, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 3 9 0 1 6 7
def clause : Clause := [[(-1,[16, 379]), (-1,[167, 39]), (1,[67, 139]), (-1,[17, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 3 9 0 1 7 8
def clause : Clause := [[(-1,[17, 389]), (-1,[178, 39]), (1,[78, 139]), (-1,[18, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 4 1 0 3 6 9
def clause : Clause := [[(-1,[36, 149]), (-1,[369, 14]), (1,[69, 134]), (-1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 4 9 0 1 6 8
def clause : Clause := [[(-1,[16, 489]), (-1,[168, 49]), (-1,[68, 149]), (1,[18, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 5 1 0 6 7 8
def clause : Clause := [[(-1,[67, 158]), (-1,[678, 15]), (1,[78, 156]), (-1,[68, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 1 7 0 4 6 9
def clause : Clause := [[(-1,[46, 179]), (-1,[469, 17]), (-1,[69, 147]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 1 9 3 4 6 7
def clause : Clause := [[(-1,[346, 179]), (-1,[467, 139]), (-1,[367, 149]), (1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 6 8 0 4 1 7
def clause : Clause := [[(1,[14, 678]), (-1,[147, 68]), (-1,[17, 468]), (-1,[47, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 6 9 0 4 1 7
def clause : Clause := [[(-1,[14, 679]), (-1,[147, 69]), (-1,[17, 469]), (1,[47, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C212

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,5,6,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.1
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 4 7 1 true (59/100) (69/125) (38/125) (522729/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (59/100) (21800492647/62500000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (21800492647/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21800492647/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (69/125) (15265045197/50000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,7) true (15265045197/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-15265045197/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,7,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    signed_clause hs C141.terms (by
      have h := p.upper_area.2
      norm_num [C141.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel true (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel false (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel false (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel true (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [34, 85, 68], ⟨26, false, (390157/1000000)⟩⟩, ⟨.polynomial 1, [92, 75, 63], ⟨29, true, (312129/1000000)⟩⟩, ⟨.polynomial 1, [32, 76, 64], ⟨27, false, (39107/125000)⟩⟩, ⟨.polynomial 2, [91, 77, 52], ⟨39, true, (1811/5000)⟩⟩, ⟨.polynomial 3, [51, 48, 46], ⟨145, true, (61431/200000)⟩⟩, ⟨.polynomial 3, [9, 49, 47], ⟨457, false, (3939/12500)⟩⟩, ⟨.polynomial 4, [9, 50, 43], ⟨479, false, (619/2000)⟩⟩, ⟨.polynomial 5, [102, 90, 100, 96, 40], ⟨13, true, (6139/50000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (6139/50000)⟩, ⟨479, false, (619/2000)⟩, ⟨457, false, (3939/12500)⟩, ⟨145, true, (61431/200000)⟩, ⟨39, true, (1811/5000)⟩, ⟨27, false, (39107/125000)⟩, ⟨29, true, (312129/1000000)⟩, ⟨26, false, (390157/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [103, 81, 6, 95, 35], ⟨28, true, (13117/100000)⟩⟩, ⟨.polynomial 7, [95, 82, 93, 89, 31], ⟨49, true, (357101/1000000)⟩⟩, ⟨.polynomial 8, [105, 79, 103, 82, 44], ⟨123, true, (1508/15625)⟩⟩, ⟨.polynomial 9, [80, 75, 79, 76, 29], ⟨126, true, (143467/1000000)⟩⟩, ⟨.polynomial 10, [107, 67, 101, 82, 40], ⟨235, true, (67823/500000)⟩⟩, ⟨.polynomial 11, [108, 61, 9, 83, 41], ⟨239, true, (26461/200000)⟩⟩, ⟨.polynomial 12, [74, 60, 71, 9, 26], ⟨148, true, (43021/250000)⟩⟩, ⟨.polynomial 13, [104, 60, 95, 76, 41], ⟨359, true, (30123/200000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (30123/200000)⟩, ⟨148, true, (43021/250000)⟩, ⟨239, true, (26461/200000)⟩, ⟨235, true, (67823/500000)⟩, ⟨126, true, (143467/1000000)⟩, ⟨123, true, (1508/15625)⟩, ⟨49, true, (357101/1000000)⟩, ⟨28, true, (13117/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [97, 61, 96, 62, 42], ⟨589, true, (102547/1000000)⟩⟩, ⟨.polynomial 15, [110, 12, 100, 86, 33], ⟨14, true, (21607/100000)⟩⟩, ⟨.polynomial 16, [87, 60, 83, 62, 22], ⟨127, true, (85031/500000)⟩⟩, ⟨.polynomial 17, [79, 61, 75, 63, 23], ⟨137, true, (98663/500000)⟩⟩, ⟨.polynomial 18, [11, 68, 93, 90, 33], ⟨38, true, (128923/1000000)⟩⟩, ⟨.polynomial 19, [105, 4, 94, 67, 43], ⟨489, true, (110637/1000000)⟩⟩, ⟨.polynomial 20, [20, 67, 102, 88, 46], ⟨259, true, (92273/500000)⟩⟩, ⟨.polynomial 21, [13, 85, 97, 89, 53], ⟨479, true, (35937/250000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (35937/250000)⟩, ⟨259, true, (92273/500000)⟩, ⟨489, true, (110637/1000000)⟩, ⟨38, true, (128923/1000000)⟩, ⟨137, true, (98663/500000)⟩, ⟨127, true, (85031/500000)⟩, ⟨14, true, (21607/100000)⟩, ⟨589, true, (102547/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [104, 2, 97, 69, 48], ⟨589, true, (12183/100000)⟩⟩, ⟨.polynomial 23, [63, 97, 76, 94, 79, 93, 42], ⟨136, true, (61381/500000)⟩⟩, ⟨.polynomial 24, [1, 118, 99, 90, 106, 89, 48], ⟨269, true, (120931/1000000)⟩⟩, ⟨.polynomial 25, [22, 89, 69, 93, 71, 4, 41], ⟨457, true, (20687/125000)⟩⟩, ⟨.polynomial 26, [19, 79, 101, 99, 26, 80, 41], ⟨36, true, (67413/500000)⟩⟩, ⟨.polynomial 27, [68, 87, 72, 9, 14, 82, 35], ⟨146, true, (3013/25000)⟩⟩, ⟨.polynomial 28, [124, 81, 98, 26, 115, 16, 40], ⟨26, true, (19997/200000)⟩⟩, ⟨.polynomial 29, [70, 27, 107, 85, 109, 82, 36], ⟨16, true, (139611/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (139611/1000000)⟩, ⟨26, true, (19997/200000)⟩, ⟨146, true, (3013/25000)⟩, ⟨36, true, (67413/500000)⟩, ⟨457, true, (20687/125000)⟩, ⟨269, true, (120931/1000000)⟩, ⟨136, true, (61381/500000)⟩, ⟨589, true, (12183/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [0, 78, 71, 118, 108, 27, 53], ⟨456, true, (103277/1000000)⟩⟩, ⟨.polynomial 31, [95, 15, 107, 102, 31, 77, 36], ⟨27, true, (38781/200000)⟩⟩, ⟨.polynomial 32, [69, 16, 108, 4, 109, 78, 37], ⟨67, true, (115539/1000000)⟩⟩, ⟨.polynomial 33, [75, 104, 97, 30, 12, 79, 38], ⟨257, true, (37411/200000)⟩⟩, ⟨.polynomial 34, [11, 121, 109, 3, 116, 79, 58], ⟨469, true, (64701/500000)⟩⟩, ⟨.polynomial 35, [126, 81, 120, 95, 29, 9, 46], ⟨47, true, (94423/500000)⟩⟩, ⟨.polynomial 36, [122, 76, 16, 6, 28, 77, 57], ⟨146, true, (150241/1000000)⟩⟩, ⟨.polynomial 37, [123, 76, 17, 118, 112, 83, 63], ⟨178, true, (25737/200000)⟩⟩]
def state4 : List Endpoint := [⟨178, true, (25737/200000)⟩, ⟨146, true, (150241/1000000)⟩, ⟨47, true, (94423/500000)⟩, ⟨469, true, (64701/500000)⟩, ⟨257, true, (37411/200000)⟩, ⟨67, true, (115539/1000000)⟩, ⟨27, true, (38781/200000)⟩, ⟨456, true, (103277/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [102, 116, 114, 103, 38, 76, 37], ⟨689, true, (74037/500000)⟩⟩, ⟨.polynomial 39, [102, 80, 36, 93, 97, 84, 52], ⟨568, true, (123329/1000000)⟩⟩, ⟨.polynomial 40, [137, 82, 29, 116, 131, 104, 75], ⟨379, true, (2309/20000)⟩⟩, ⟨.polynomial 41, [129, 78, 10, 117, 128, 83, 36], ⟨56, true, (31091/200000)⟩⟩, ⟨.polynomial 42, [13, 129, 112], ⟨24, true, (57197/200000)⟩⟩, ⟨.polynomial 43, [11, 119, 107], ⟨29, true, (75981/200000)⟩⟩, ⟨.polynomial 44, [8, 120, 22], ⟨49, true, (212797/500000)⟩⟩, ⟨.polynomial 45, [15, 123, 86], ⟨18, true, (325611/1000000)⟩⟩]
def state5 : List Endpoint := [⟨18, true, (325611/1000000)⟩, ⟨49, true, (212797/500000)⟩, ⟨29, true, (75981/200000)⟩, ⟨24, true, (57197/200000)⟩, ⟨56, true, (31091/200000)⟩, ⟨379, true, (2309/20000)⟩, ⟨568, true, (123329/1000000)⟩, ⟨689, true, (74037/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨18, true, (325611/1000000)⟩, ⟨49, true, (212797/500000)⟩, ⟨29, true, (75981/200000)⟩, ⟨24, true, (57197/200000)⟩, ⟨56, true, (31091/200000)⟩, ⟨379, true, (2309/20000)⟩, ⟨568, true, (123329/1000000)⟩, ⟨689, true, (74037/500000)⟩, ⟨178, true, (25737/200000)⟩, ⟨146, true, (150241/1000000)⟩, ⟨47, true, (94423/500000)⟩, ⟨469, true, (64701/500000)⟩, ⟨257, true, (37411/200000)⟩, ⟨67, true, (115539/1000000)⟩, ⟨27, true, (38781/200000)⟩, ⟨456, true, (103277/1000000)⟩, ⟨16, true, (139611/1000000)⟩, ⟨36, true, (67413/500000)⟩, ⟨457, true, (20687/125000)⟩, ⟨269, true, (120931/1000000)⟩, ⟨136, true, (61381/500000)⟩, ⟨589, true, (12183/100000)⟩, ⟨479, true, (35937/250000)⟩, ⟨259, true, (92273/500000)⟩, ⟨489, true, (110637/1000000)⟩, ⟨38, true, (128923/1000000)⟩, ⟨137, true, (98663/500000)⟩, ⟨127, true, (85031/500000)⟩, ⟨359, true, (30123/200000)⟩, ⟨239, true, (26461/200000)⟩, ⟨235, true, (67823/500000)⟩, ⟨126, true, (143467/1000000)⟩, ⟨123, true, (1508/15625)⟩, ⟨28, true, (13117/100000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨26, false, (390157/1000000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨169, false, (272033873343/500000000000)⟩, ⟨158, false, (97986535629/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨349, false, (179866830323/250000000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨19, false, (354407836817/1000000000000)⟩, ⟨18, false, (691429/1000000)⟩, ⟨58, false, (21049/25000)⟩, ⟨15, false, (578443278539/1000000000000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨48, false, (284561/500000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨34, false, (678927421607/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨12, false, (337709826467/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15265045197/50000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (25873162979/62500000000)⟩, ⟨247, true, (40354007879/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (321072578393/1000000000000)⟩, ⟨35, true, (70549/125000)⟩, ⟨34, true, (21800492647/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 36, 37, 39, 42, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 98, 99, 100, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 121, 122, 124, 125, 127, 128, 130, 131, 132, 133, 134, 137, 138, 141, 143] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [13, 97, 67], ⟨78, true, (301539/1000000)⟩⟩, ⟨.polynomial 47, [14, 97, 67], ⟨69, true, (301539/1000000)⟩⟩, ⟨.polynomial 48, [99, 54, 9], ⟨69, false, (300443/500000)⟩⟩, ⟨.polynomial 49, [94, 91, 18], ⟨245, true, (289277/1000000)⟩⟩, ⟨.polynomial 50, [16, 31, 76], ⟨125, true, (450117/1000000)⟩⟩, ⟨.polynomial 51, [36, 92, 74], ⟨128, true, (329467/1000000)⟩⟩, ⟨.polynomial 52, [33, 92, 74], ⟨129, true, (178031/500000)⟩⟩, ⟨.polynomial 53, [94, 26, 14], ⟨289, true, (72401/200000)⟩⟩]
def state6 : List Endpoint := [⟨289, true, (72401/200000)⟩, ⟨129, true, (178031/500000)⟩, ⟨128, true, (329467/1000000)⟩, ⟨125, true, (450117/1000000)⟩, ⟨245, true, (289277/1000000)⟩, ⟨69, false, (300443/500000)⟩, ⟨69, true, (301539/1000000)⟩, ⟨78, true, (301539/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [91, 86, 19], ⟨349, true, (157701/500000)⟩⟩, ⟨.polynomial 55, [54, 35, 81], ⟨357, false, (109253/200000)⟩⟩, ⟨.polynomial 56, [30, 89, 79], ⟨138, true, (154381/500000)⟩⟩, ⟨.polynomial 57, [37, 16, 79], ⟨139, true, (25361/62500)⟩⟩, ⟨.polynomial 58, [30, 86, 84], ⟨145, true, (43937/125000)⟩⟩, ⟨.polynomial 59, [87, 35, 81], ⟨149, true, (82437/250000)⟩⟩, ⟨.polynomial 60, [117, 79], ⟨248, true, (60933/500000)⟩⟩, ⟨.polynomial 61, [17, 12], ⟨26, true, (156757/1000000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (156757/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨149, true, (82437/250000)⟩, ⟨145, true, (43937/125000)⟩, ⟨139, true, (25361/62500)⟩, ⟨138, true, (154381/500000)⟩, ⟨357, false, (109253/200000)⟩, ⟨349, true, (157701/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [14, 78], ⟨269, true, (2414/15625)⟩⟩, ⟨.polynomial 63, [31, 53], ⟨67, true, (7497/62500)⟩⟩, ⟨.polynomial 64, [11, 56], ⟨126, true, (33339/200000)⟩⟩, ⟨.polynomial 65, [96, 9], ⟨358, true, (65009/500000)⟩⟩, ⟨.polynomial 66, [122], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 67, [8], ⟨134, false, (81063/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [87, 113, 126, 6, 122, 45, 97], ⟨569, true, (137799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [85, 109, 119, 37, 132, 82], ⟨37, false, (475213/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (475213/1000000)⟩, ⟨569, true, (137799/1000000)⟩, ⟨134, false, (81063/125000)⟩, ⟨13, true, (279/1000)⟩, ⟨358, true, (65009/500000)⟩, ⟨126, true, (33339/200000)⟩, ⟨67, true, (7497/62500)⟩, ⟨269, true, (2414/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [86, 110, 120, 38, 27, 81], ⟨47, false, (109457/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [87, 111, 121, 39, 89, 78], ⟨17, false, (35653/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [88, 112, 122, 40, 59, 78], ⟨78, false, (503579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [89, 113, 123, 41, 92, 78], ⟨247, false, (306203/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [90, 114, 124, 42, 136, 77], ⟨127, false, (301841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [91, 115, 125, 43, 92, 77], ⟨278, false, (574557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [92, 116, 126, 44, 136, 60, 58], ⟨357, true, (110697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [93, 117, 127, 45, 48, 125, 109], ⟨367, true, (100797/1000000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (100797/1000000)⟩, ⟨357, true, (110697/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨247, false, (306203/500000)⟩, ⟨78, false, (503579/1000000)⟩, ⟨17, false, (35653/125000)⟩, ⟨47, false, (109457/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [94, 118, 128, 46, 135, 17, 56], ⟨478, true, (144117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [95, 119, 129, 47, 34, 122], ⟨479, true, (156517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [96, 120, 130, 48, 129, 26], ⟨789, true, (196867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [96, 118, 139, 52, 137, 115, 22], ⟨156, true, (332489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [97, 119, 140, 53, 135, 62, 110], ⟨167, true, (10729/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [93, 109, 136, 138, 21, 125, 18], ⟨267, true, (115099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [93, 44, 135, 42, 147, 68, 131], ⟨236, true, (9771/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [93, 108, 136, 55, 144, 26, 115], ⟨456, true, (31689/200000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (31689/200000)⟩, ⟨236, true, (9771/100000)⟩, ⟨267, true, (115099/1000000)⟩, ⟨167, true, (10729/100000)⟩, ⟨156, true, (332489/1000000)⟩, ⟨789, true, (196867/1000000)⟩, ⟨479, true, (156517/1000000)⟩, ⟨478, true, (144117/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [94, 109, 137, 56, 50, 114, 7], ⟨467, true, (116213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [95, 110, 138, 57, 42, 27, 65], ⟨469, true, (182471/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [15, 109, 139, 24, 137, 7], ⟨689, true, (164523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [95, 8, 139, 42, 152, 136, 72], ⟨237, true, (26769/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [16, 3, 6, 135, 137, 125, 121], ⟨368, true, (24249/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [96, 3, 28, 136, 94, 85], ⟨169, false, (22379/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [96, 52, 133, 134, 132, 116, 11], ⟨679, true, (53397/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [96, 115, 133, 74, 43, 34, 122], ⟨457, true, (88051/500000)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (88051/500000)⟩, ⟨679, true, (53397/500000)⟩, ⟨169, false, (22379/50000)⟩, ⟨368, true, (24249/200000)⟩, ⟨237, true, (26769/250000)⟩, ⟨689, true, (164523/1000000)⟩, ⟨469, true, (182471/1000000)⟩, ⟨467, true, (116213/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨457, true, (88051/500000)⟩, ⟨679, true, (53397/500000)⟩, ⟨169, false, (22379/50000)⟩, ⟨368, true, (24249/200000)⟩, ⟨237, true, (26769/250000)⟩, ⟨689, true, (164523/1000000)⟩, ⟨469, true, (182471/1000000)⟩, ⟨456, true, (31689/200000)⟩, ⟨236, true, (9771/100000)⟩, ⟨167, true, (10729/100000)⟩, ⟨156, true, (332489/1000000)⟩, ⟨789, true, (196867/1000000)⟩, ⟨479, true, (156517/1000000)⟩, ⟨478, true, (144117/1000000)⟩, ⟨367, true, (100797/1000000)⟩, ⟨357, true, (110697/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨78, false, (503579/1000000)⟩, ⟨17, false, (35653/125000)⟩, ⟨47, false, (109457/250000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨569, true, (137799/1000000)⟩, ⟨134, false, (81063/125000)⟩, ⟨13, true, (279/1000)⟩, ⟨358, true, (65009/500000)⟩, ⟨269, true, (2414/15625)⟩, ⟨26, true, (156757/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨149, true, (82437/250000)⟩, ⟨139, true, (25361/62500)⟩, ⟨138, true, (154381/500000)⟩, ⟨349, true, (157701/500000)⟩, ⟨129, true, (178031/500000)⟩, ⟨128, true, (329467/1000000)⟩, ⟨125, true, (450117/1000000)⟩, ⟨18, true, (325611/1000000)⟩, ⟨29, true, (75981/200000)⟩, ⟨379, true, (2309/20000)⟩, ⟨178, true, (25737/200000)⟩, ⟨146, true, (150241/1000000)⟩, ⟨47, true, (94423/500000)⟩, ⟨257, true, (37411/200000)⟩, ⟨27, true, (38781/200000)⟩, ⟨136, true, (61381/500000)⟩, ⟨589, true, (12183/100000)⟩, ⟨489, true, (110637/1000000)⟩, ⟨38, true, (128923/1000000)⟩, ⟨137, true, (98663/500000)⟩, ⟨127, true, (85031/500000)⟩, ⟨123, true, (1508/15625)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨158, false, (97986535629/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨349, false, (179866830323/250000000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨48, false, (284561/500000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨34, false, (678927421607/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15265045197/50000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (40354007879/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (321072578393/1000000000000)⟩, ⟨35, true, (70549/125000)⟩, ⟨34, true, (21800492647/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 36, 37, 39, 41, 42, 43, 48, 50, 53, 56, 57, 58, 60, 62, 68, 69, 72, 73, 74, 75, 80, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 105, 106, 107, 108, 109, 110, 111, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140, 141, 143, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 155, 157] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [64, 77, 93, 49, 95, 10, 22], ⟨567, true, (37933/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [62, 7, 87, 91, 5, 97, 94], ⟨267, true, (63139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [62, 83, 50, 17, 26, 108], ⟨17, true, (48411/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [61, 81, 6, 47, 92, 86, 16], ⟨467, true, (33633/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [62, 82, 7, 48, 36, 33, 50], ⟨469, true, (183439/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [62, 10, 91, 8, 29, 41, 108], ⟨16, true, (178213/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [63, 11, 92, 9, 56, 40, 39], ⟨126, true, (183193/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 3,1, true⟩, [64, 12, 93, 10, 38, 37], ⟨136, true, (63553/500000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (63553/500000)⟩, ⟨126, true, (183193/1000000)⟩, ⟨16, true, (178213/1000000)⟩, ⟨469, true, (183439/1000000)⟩, ⟨467, true, (33633/250000)⟩, ⟨17, true, (48411/500000)⟩, ⟨267, true, (63139/500000)⟩, ⟨567, true, (37933/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 89, 91, 8, 119, 118, 32], ⟨37, true, (344919/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 90, 92, 9, 107, 44], ⟨127, true, (4431/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 91, 93, 10, 72, 33], ⟨347, false, (244321/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [67, 92, 94, 11, 103, 71], ⟨357, false, (495749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [68, 93, 95, 12, 96, 67], ⟨479, false, (147163/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [69, 94, 96, 13, 98, 67], ⟨578, false, (475677/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [69, 91, 26, 97, 121, 50, 114], ⟨78, true, (185807/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 92, 27, 98, 97, 93, 20], ⟨678, true, (13303/125000)⟩⟩]
def state13 : List Endpoint := [⟨678, true, (13303/125000)⟩, ⟨78, true, (185807/500000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨357, false, (495749/1000000)⟩, ⟨347, false, (244321/500000)⟩, ⟨127, true, (4431/25000)⟩, ⟨37, true, (344919/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [37, 35], ⟨13, false, (550277/1000000)⟩⟩, ⟨.polynomial 0, [44, 125, 114], ⟨24, true, (342757/1000000)⟩⟩, ⟨.polynomial 2, [9, 119, 56], ⟨39, true, (553369/1000000)⟩⟩, ⟨.polynomial 69, [60, 120, 31], ⟨49, true, (438363/1000000)⟩⟩, ⟨.polynomial 70, [125, 17, 101], ⟨15, true, (141411/500000)⟩⟩, ⟨.polynomial 71, [15, 123, 99], ⟨18, true, (364213/1000000)⟩⟩, ⟨.polynomial 72, [119, 117, 29], ⟨245, true, (68889/200000)⟩⟩, ⟨.polynomial 73, [120, 49, 18], ⟨249, true, (86187/200000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (86187/200000)⟩, ⟨245, true, (68889/200000)⟩, ⟨18, true, (364213/1000000)⟩, ⟨15, true, (141411/500000)⟩, ⟨49, true, (438363/1000000)⟩, ⟨39, true, (553369/1000000)⟩, ⟨24, true, (342757/1000000)⟩, ⟨13, false, (550277/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [66, 14, 105], ⟨125, true, (91459/200000)⟩⟩, ⟨.polynomial 75, [18, 119, 103], ⟨128, true, (369193/1000000)⟩⟩, ⟨.polynomial 76, [16, 119, 103], ⟨129, true, (9081/25000)⟩⟩, ⟨.polynomial 77, [117, 41, 23], ⟨347, true, (328329/1000000)⟩⟩, ⟨.polynomial 78, [20, 31, 106], ⟨138, true, (341351/1000000)⟩⟩, ⟨.polynomial 79, [43, 32, 13], ⟨378, true, (164233/500000)⟩⟩, ⟨.polynomial 80, [33, 116, 35], ⟨389, true, (23673/62500)⟩⟩, ⟨.polynomial 3, [31, 114, 112], ⟨145, true, (181051/500000)⟩⟩]
def state15 : List Endpoint := [⟨145, true, (181051/500000)⟩, ⟨389, true, (23673/62500)⟩, ⟨378, true, (164233/500000)⟩, ⟨138, true, (341351/1000000)⟩, ⟨347, true, (328329/1000000)⟩, ⟨129, true, (9081/25000)⟩, ⟨128, true, (369193/1000000)⟩, ⟨125, true, (91459/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨145, true, (181051/500000)⟩, ⟨389, true, (23673/62500)⟩, ⟨378, true, (164233/500000)⟩, ⟨138, true, (341351/1000000)⟩, ⟨347, true, (328329/1000000)⟩, ⟨129, true, (9081/25000)⟩, ⟨128, true, (369193/1000000)⟩, ⟨125, true, (91459/200000)⟩, ⟨249, true, (86187/200000)⟩, ⟨245, true, (68889/200000)⟩, ⟨18, true, (364213/1000000)⟩, ⟨15, true, (141411/500000)⟩, ⟨49, true, (438363/1000000)⟩, ⟨39, true, (553369/1000000)⟩, ⟨24, true, (342757/1000000)⟩, ⟨13, false, (550277/1000000)⟩, ⟨678, true, (13303/125000)⟩, ⟨78, true, (185807/500000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨357, false, (495749/1000000)⟩, ⟨347, false, (244321/500000)⟩, ⟨37, true, (344919/1000000)⟩, ⟨469, true, (183439/1000000)⟩, ⟨467, true, (33633/250000)⟩, ⟨267, true, (63139/500000)⟩, ⟨567, true, (37933/250000)⟩, ⟨679, true, (53397/500000)⟩, ⟨169, false, (22379/50000)⟩, ⟨368, true, (24249/200000)⟩, ⟨456, true, (31689/200000)⟩, ⟨236, true, (9771/100000)⟩, ⟨167, true, (10729/100000)⟩, ⟨789, true, (196867/1000000)⟩, ⟨478, true, (144117/1000000)⟩, ⟨367, true, (100797/1000000)⟩, ⟨357, true, (110697/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨78, false, (503579/1000000)⟩, ⟨47, false, (109457/250000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨134, false, (81063/125000)⟩, ⟨13, true, (279/1000)⟩, ⟨358, true, (65009/500000)⟩, ⟨248, true, (60933/500000)⟩, ⟨139, true, (25361/62500)⟩, ⟨29, true, (75981/200000)⟩, ⟨178, true, (25737/200000)⟩, ⟨146, true, (150241/1000000)⟩, ⟨27, true, (38781/200000)⟩, ⟨589, true, (12183/100000)⟩, ⟨38, true, (128923/1000000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨48, false, (284561/500000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨34, false, (678927421607/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (321072578393/1000000000000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28, 30, 31, 33, 34, 35, 39, 40, 41, 43, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 60, 62, 69, 71, 72, 75, 77, 79, 80, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 142, 144] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [82, 26, 32], ⟨156, true, (176011/500000)⟩⟩, ⟨.polynomial 82, [49, 79, 34], ⟨189, true, (52319/125000)⟩⟩, ⟨.polynomial 83, [109, 103, 49, 108, 74], ⟨25, true, (76511/250000)⟩⟩, ⟨.polynomial 6, [110, 100, 50, 55, 75], ⟨28, true, (144541/1000000)⟩⟩, ⟨.polynomial 10, [111, 48, 110, 100, 77], ⟨235, true, (28657/200000)⟩⟩, ⟨.polynomial 84, [112, 8, 48, 101, 78], ⟨123, true, (128003/1000000)⟩⟩, ⟨.polynomial 85, [113, 8, 28, 102, 79], ⟨237, true, (69473/500000)⟩⟩, ⟨.polynomial 11, [114, 8, 20, 103, 80], ⟨239, true, (96169/500000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (96169/500000)⟩, ⟨237, true, (69473/500000)⟩, ⟨123, true, (128003/1000000)⟩, ⟨235, true, (28657/200000)⟩, ⟨28, true, (144541/1000000)⟩, ⟨25, true, (76511/250000)⟩, ⟨189, true, (52319/125000)⟩, ⟨156, true, (176011/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [51, 8, 19, 98, 70], ⟨14, true, (289413/1000000)⟩⟩, ⟨.polynomial 87, [0, 91, 20, 93, 67], ⟨17, true, (106197/1000000)⟩⟩, ⟨.polynomial 16, [105, 92, 17, 94, 68], ⟨127, true, (44643/250000)⟩⟩, ⟨.polynomial 88, [33, 103, 109, 4, 66], ⟨379, true, (71917/500000)⟩⟩, ⟨.polynomial 19, [115, 63, 109, 98, 81], ⟨489, true, (117027/1000000)⟩⟩, ⟨.polynomial 21, [25, 105, 111, 21, 88], ⟨479, true, (8103/50000)⟩⟩, ⟨.polynomial 89, [27, 65, 115, 15, 82], ⟨359, true, (205583/1000000)⟩⟩, ⟨.polynomial 22, [116, 2, 112, 100, 85], ⟨589, true, (62053/500000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (62053/500000)⟩, ⟨359, true, (205583/1000000)⟩, ⟨479, true, (8103/50000)⟩, ⟨489, true, (117027/1000000)⟩, ⟨379, true, (71917/500000)⟩, ⟨127, true, (44643/250000)⟩, ⟨17, true, (106197/1000000)⟩, ⟨14, true, (289413/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 90, [25, 114, 101, 66, 24, 118, 56], ⟨259, true, (205887/1000000)⟩⟩, ⟨.polynomial 91, [51, 48, 19, 111, 106, 42, 38], ⟨268, true, (57683/500000)⟩⟩, ⟨.polynomial 25, [18, 110, 100, 26, 102, 1, 83], ⟨457, true, (22817/125000)⟩⟩, ⟨.polynomial 26, [15, 106, 116, 50, 66, 48, 83], ⟨36, true, (162291/1000000)⟩⟩, ⟨.polynomial 92, [26, 107, 18, 51, 25, 49, 84], ⟨136, true, (3801/25000)⟩⟩, ⟨.polynomial 93, [35, 56, 115, 43, 125, 14, 42], ⟨26, true, (81397/500000)⟩⟩, ⟨.polynomial 94, [127, 57, 52, 44, 126, 58, 43], ⟨56, true, (220209/1000000)⟩⟩, ⟨.polynomial 29, [102, 36, 122, 69, 33, 110, 82], ⟨16, true, (200777/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (200777/1000000)⟩, ⟨56, true, (220209/1000000)⟩, ⟨26, true, (81397/500000)⟩, ⟨136, true, (3801/25000)⟩, ⟨36, true, (162291/1000000)⟩, ⟨457, true, (22817/125000)⟩, ⟨268, true, (57683/500000)⟩, ⟨259, true, (205887/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 95, [40, 37, 41, 111, 123, 12, 83], ⟨67, true, (174277/1000000)⟩⟩, ⟨.polynomial 31, [117, 16, 123, 120, 72, 109, 82], ⟨27, true, (27549/125000)⟩⟩, ⟨.polynomial 31, [118, 17, 124, 121, 73, 110, 81], ⟨149, true, (69811/200000)⟩⟩, ⟨.polynomial 96, [58, 0, 114, 122, 19, 76, 69], ⟨269, true, (4239/25000)⟩⟩, ⟨.polynomial 33, [108, 123, 120, 28, 11, 112, 85], ⟨257, true, (201373/1000000)⟩⟩, ⟨.polynomial 97, [22, 112, 31, 123, 125, 53, 66], ⟨346, true, (12179/125000)⟩⟩, ⟨.polynomial 35, [136, 114, 41, 34, 73, 11, 92], ⟨47, true, (58653/250000)⟩⟩, ⟨.polynomial 98, [45, 113, 40, 21, 28, 115, 69], ⟨45, true, (321087/1000000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (321087/1000000)⟩, ⟨47, true, (58653/250000)⟩, ⟨346, true, (12179/125000)⟩, ⟨257, true, (201373/1000000)⟩, ⟨269, true, (4239/25000)⟩, ⟨149, true, (69811/200000)⟩, ⟨27, true, (27549/125000)⟩, ⟨67, true, (174277/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨45, true, (321087/1000000)⟩, ⟨47, true, (58653/250000)⟩, ⟨346, true, (12179/125000)⟩, ⟨257, true, (201373/1000000)⟩, ⟨269, true, (4239/25000)⟩, ⟨27, true, (27549/125000)⟩, ⟨67, true, (174277/1000000)⟩, ⟨16, true, (200777/1000000)⟩, ⟨56, true, (220209/1000000)⟩, ⟨26, true, (81397/500000)⟩, ⟨136, true, (3801/25000)⟩, ⟨36, true, (162291/1000000)⟩, ⟨457, true, (22817/125000)⟩, ⟨268, true, (57683/500000)⟩, ⟨589, true, (62053/500000)⟩, ⟨359, true, (205583/1000000)⟩, ⟨479, true, (8103/50000)⟩, ⟨489, true, (117027/1000000)⟩, ⟨379, true, (71917/500000)⟩, ⟨127, true, (44643/250000)⟩, ⟨17, true, (106197/1000000)⟩, ⟨14, true, (289413/1000000)⟩, ⟨239, true, (96169/500000)⟩, ⟨237, true, (69473/500000)⟩, ⟨123, true, (128003/1000000)⟩, ⟨235, true, (28657/200000)⟩, ⟨156, true, (176011/500000)⟩, ⟨145, true, (181051/500000)⟩, ⟨378, true, (164233/500000)⟩, ⟨245, true, (68889/200000)⟩, ⟨13, false, (550277/1000000)⟩, ⟨678, true, (13303/125000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨357, false, (495749/1000000)⟩, ⟨347, false, (244321/500000)⟩, ⟨37, true, (344919/1000000)⟩, ⟨469, true, (183439/1000000)⟩, ⟨679, true, (53397/500000)⟩, ⟨169, false, (22379/50000)⟩, ⟨368, true, (24249/200000)⟩, ⟨236, true, (9771/100000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨78, false, (503579/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨134, false, (81063/125000)⟩, ⟨248, true, (60933/500000)⟩, ⟨29, true, (75981/200000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨48, false, (284561/500000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨34, false, (678927421607/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 34, 41, 47, 48, 50, 51, 52, 53, 54, 55, 59, 60, 61, 63, 69, 70, 71, 73, 74, 77, 79, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [99, 74, 17, 20, 93, 80, 66], ⟨178, true, (16427/125000)⟩⟩, ⟨.polynomial 38, [89, 96, 95, 14, 49, 32, 52], ⟨689, true, (191171/1000000)⟩⟩, ⟨.polynomial 39, [89, 77, 29, 42, 86, 81, 48], ⟨568, true, (17207/100000)⟩⟩, ⟨.polynomial 42, [12, 103, 93], ⟨24, true, (174397/500000)⟩⟩, ⟨.polynomial 43, [9, 98, 92], ⟨29, true, (50799/125000)⟩⟩, ⟨.polynomial 99, [16, 105, 7], ⟨34, true, (352723/1000000)⟩⟩, ⟨.polynomial 100, [42, 50, 34], ⟨38, true, (84903/500000)⟩⟩, ⟨.polynomial 101, [43, 101, 25], ⟨39, true, (581753/1000000)⟩⟩]
def state20 : List Endpoint := [⟨39, true, (581753/1000000)⟩, ⟨38, true, (84903/500000)⟩, ⟨34, true, (352723/1000000)⟩, ⟨29, true, (50799/125000)⟩, ⟨24, true, (174397/500000)⟩, ⟨568, true, (17207/100000)⟩, ⟨689, true, (191171/1000000)⟩, ⟨178, true, (16427/125000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [9, 102, 24], ⟨49, true, (61209/125000)⟩⟩, ⟨.polynomial 102, [107, 29, 87], ⟨15, true, (292197/1000000)⟩⟩, ⟨.polynomial 103, [18, 105, 7], ⟨58, true, (485279/1000000)⟩⟩, ⟨.polynomial 45, [18, 106, 86], ⟨18, true, (386777/1000000)⟩⟩, ⟨.polynomial 46, [18, 107, 43], ⟨78, true, (373701/1000000)⟩⟩, ⟨.polynomial 47, [19, 107, 51], ⟨69, true, (374071/1000000)⟩⟩, ⟨.polynomial 48, [109, 78, 12], ⟨69, false, (557789/1000000)⟩⟩, ⟨.polynomial 104, [105, 19, 52], ⟨249, true, (445999/1000000)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (445999/1000000)⟩, ⟨69, false, (557789/1000000)⟩, ⟨69, true, (374071/1000000)⟩, ⟨78, true, (373701/1000000)⟩, ⟨18, true, (386777/1000000)⟩, ⟨58, true, (485279/1000000)⟩, ⟨15, true, (292197/1000000)⟩, ⟨49, true, (61209/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 50, [19, 35, 94], ⟨125, true, (94589/200000)⟩⟩, ⟨.polynomial 105, [60, 59, 16], ⟨128, false, (372491/500000)⟩⟩, ⟨.polynomial 52, [37, 106, 92], ⟨129, true, (91143/250000)⟩⟩, ⟨.polynomial 53, [32, 23, 17], ⟨289, true, (476097/1000000)⟩⟩, ⟨.polynomial 106, [55, 38, 53], ⟨349, false, (319567/500000)⟩⟩, ⟨.polynomial 107, [61, 104, 19], ⟨389, true, (50677/125000)⟩⟩, ⟨.polynomial 58, [34, 102, 100], ⟨145, true, (46067/125000)⟩⟩, ⟨.polynomial 108, [19, 90], ⟨28, true, (619/4000)⟩⟩]
def state22 : List Endpoint := [⟨28, true, (619/4000)⟩, ⟨145, true, (46067/125000)⟩, ⟨389, true, (50677/125000)⟩, ⟨349, false, (319567/500000)⟩, ⟨289, true, (476097/1000000)⟩, ⟨129, true, (91143/250000)⟩, ⟨128, false, (372491/500000)⟩, ⟨125, true, (94589/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 61, [19, 9], ⟨26, true, (184807/1000000)⟩⟩, ⟨.polynomial 62, [11, 96], ⟨269, true, (191659/1000000)⟩⟩, ⟨.polynomial 64, [7, 65], ⟨126, true, (41013/200000)⟩⟩, ⟨.polynomial 65, [55, 61], ⟨358, true, (16929/100000)⟩⟩, ⟨.polynomial 109, [54, 82], ⟨146, true, (179583/1000000)⟩⟩, ⟨.polynomial 66, [19], ⟨13, true, (292197/1000000)⟩⟩, ⟨.polynomial 66, [60], ⟨15, false, (550277/1000000)⟩⟩, ⟨.polynomial 67, [8], ⟨134, false, (78933/125000)⟩⟩]
def state23 : List Endpoint := [⟨134, false, (78933/125000)⟩, ⟨15, false, (550277/1000000)⟩, ⟨13, true, (292197/1000000)⟩, ⟨146, true, (179583/1000000)⟩, ⟨358, true, (16929/100000)⟩, ⟨126, true, (41013/200000)⟩, ⟨269, true, (191659/1000000)⟩, ⟨26, true, (184807/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [103, 120, 126, 37, 28, 98], ⟨47, false, (213059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [104, 121, 127, 38, 9, 97], ⟨78, false, (499183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [105, 122, 128, 39, 135, 59, 49], ⟨357, true, (249313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [106, 123, 129, 40, 46, 76, 118], ⟨367, true, (21359/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [107, 124, 130, 41, 28, 58], ⟨379, true, (144311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [108, 125, 131, 42, 136, 84, 54], ⟨478, true, (237/1600)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [109, 126, 132, 43, 29, 22], ⟨479, true, (87217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [110, 127, 133, 44, 132, 19], ⟨789, true, (218137/1000000)⟩⟩]
def state24 : List Endpoint := [⟨789, true, (218137/1000000)⟩, ⟨479, true, (87217/500000)⟩, ⟨478, true, (237/1600)⟩, ⟨379, true, (144311/1000000)⟩, ⟨367, true, (21359/200000)⟩, ⟨357, true, (249313/1000000)⟩, ⟨78, false, (499183/1000000)⟩, ⟨47, false, (213059/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [110, 42, 140, 51, 60, 89, 120], ⟨167, true, (1706/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [10, 119, 61, 139, 37, 70, 132], ⟨247, true, (372301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [8, 73, 137, 48, 33, 3, 59], ⟨469, true, (3237/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [9, 74, 138, 49, 140, 119, 57], ⟨569, true, (71757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [108, 42, 30, 139, 146, 136, 66], ⟨236, true, (25993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,8, true⟩, [109, 5, 139, 32, 114, 100], ⟨378, false, (50323/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [109, 3, 20, 136, 138, 131, 24], ⟨368, true, (64541/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [109, 44, 60, 136, 135, 123, 7], ⟨679, true, (109619/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (109619/1000000)⟩, ⟨368, true, (64541/500000)⟩, ⟨378, false, (50323/100000)⟩, ⟨236, true, (25993/250000)⟩, ⟨569, true, (71757/500000)⟩, ⟨469, true, (3237/15625)⟩, ⟨247, true, (372301/1000000)⟩, ⟨167, true, (1706/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨679, true, (109619/1000000)⟩, ⟨368, true, (64541/500000)⟩, ⟨378, false, (50323/100000)⟩, ⟨236, true, (25993/250000)⟩, ⟨569, true, (71757/500000)⟩, ⟨469, true, (3237/15625)⟩, ⟨247, true, (372301/1000000)⟩, ⟨167, true, (1706/15625)⟩, ⟨789, true, (218137/1000000)⟩, ⟨479, true, (87217/500000)⟩, ⟨478, true, (237/1600)⟩, ⟨379, true, (144311/1000000)⟩, ⟨367, true, (21359/200000)⟩, ⟨357, true, (249313/1000000)⟩, ⟨78, false, (499183/1000000)⟩, ⟨47, false, (213059/500000)⟩, ⟨134, false, (78933/125000)⟩, ⟨13, true, (292197/1000000)⟩, ⟨146, true, (179583/1000000)⟩, ⟨358, true, (16929/100000)⟩, ⟨126, true, (41013/200000)⟩, ⟨269, true, (191659/1000000)⟩, ⟨26, true, (184807/1000000)⟩, ⟨145, true, (46067/125000)⟩, ⟨349, false, (319567/500000)⟩, ⟨128, false, (372491/500000)⟩, ⟨125, true, (94589/200000)⟩, ⟨18, true, (386777/1000000)⟩, ⟨58, true, (485279/1000000)⟩, ⟨15, true, (292197/1000000)⟩, ⟨39, true, (581753/1000000)⟩, ⟨38, true, (84903/500000)⟩, ⟨34, true, (352723/1000000)⟩, ⟨29, true, (50799/125000)⟩, ⟨689, true, (191171/1000000)⟩, ⟨178, true, (16427/125000)⟩, ⟨45, true, (321087/1000000)⟩, ⟨47, true, (58653/250000)⟩, ⟨346, true, (12179/125000)⟩, ⟨257, true, (201373/1000000)⟩, ⟨27, true, (27549/125000)⟩, ⟨136, true, (3801/25000)⟩, ⟨268, true, (57683/500000)⟩, ⟨589, true, (62053/500000)⟩, ⟨127, true, (44643/250000)⟩, ⟨17, true, (106197/1000000)⟩, ⟨14, true, (289413/1000000)⟩, ⟨237, true, (69473/500000)⟩, ⟨123, true, (128003/1000000)⟩, ⟨156, true, (176011/500000)⟩, ⟨245, true, (68889/200000)⟩, ⟨678, true, (13303/125000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨347, false, (244321/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 27, 30, 31, 36, 37, 38, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 53, 58, 61, 62, 67, 68, 69, 71, 72, 74, 77, 79, 80, 81, 83, 90, 91, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [25, 83, 42, 20, 50, 23, 89], ⟨456, true, (167057/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [26, 84, 43, 21, 7, 88, 11], ⟨467, true, (447/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [73, 84, 97, 46, 52, 25, 90], ⟨457, true, (189297/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [74, 85, 98, 47, 99, 52, 7], ⟨567, true, (31611/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [58, 2, 16, 42, 52, 102, 48], ⟨126, true, (220463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [29, 10, 95, 43, 52, 11, 100], ⟨267, true, (148533/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [8, 57, 7, 18, 23, 51, 33], ⟨16, true, (205077/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [71, 92, 94, 4, 53, 36], ⟨17, true, (107937/1000000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (107937/1000000)⟩, ⟨16, true, (205077/1000000)⟩, ⟨267, true, (148533/1000000)⟩, ⟨126, true, (220463/1000000)⟩, ⟨567, true, (31611/200000)⟩, ⟨457, true, (189297/1000000)⟩, ⟨467, true, (447/3125)⟩, ⟨456, true, (167057/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [72, 93, 95, 5, 106, 34], ⟨127, true, (45369/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [73, 94, 96, 6, 78, 25], ⟨347, false, (477927/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [73, 92, 19, 97, 42, 27, 40], ⟨37, true, (357903/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 93, 20, 98, 117, 38, 111], ⟨78, true, (24677/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 94, 21, 99, 98, 95, 46], ⟨678, true, (4457/40000)⟩⟩, ⟨.polynomial 0, [35, 120, 110], ⟨24, true, (370807/1000000)⟩⟩, ⟨.polynomial 2, [3, 115, 25], ⟨39, true, (297607/500000)⟩⟩, ⟨.polynomial 69, [52, 116, 24], ⟨49, true, (251023/500000)⟩⟩]
def state27 : List Endpoint := [⟨49, true, (251023/500000)⟩, ⟨39, true, (297607/500000)⟩, ⟨24, true, (370807/1000000)⟩, ⟨678, true, (4457/40000)⟩, ⟨78, true, (24677/62500)⟩, ⟨37, true, (357903/1000000)⟩, ⟨347, false, (477927/1000000)⟩, ⟨127, true, (45369/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [121, 8, 101], ⟨15, true, (293937/1000000)⟩⟩, ⟨.polynomial 71, [10, 119, 100], ⟨18, true, (391077/1000000)⟩⟩, ⟨.polynomial 110, [6, 119, 26], ⟨89, true, (705969/1000000)⟩⟩, ⟨.polynomial 72, [116, 115, 18], ⟨245, true, (353057/1000000)⟩⟩, ⟨.polynomial 111, [117, 14, 18], ⟨247, true, (384573/1000000)⟩⟩, ⟨.polynomial 73, [118, 42, 26], ⟨249, true, (491827/1000000)⟩⟩, ⟨.polynomial 74, [61, 13, 107], ⟨125, true, (475849/1000000)⟩⟩, ⟨.polynomial 75, [18, 65, 106], ⟨128, true, (428829/1000000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (428829/1000000)⟩, ⟨125, true, (475849/1000000)⟩, ⟨249, true, (491827/1000000)⟩, ⟨247, true, (384573/1000000)⟩, ⟨245, true, (353057/1000000)⟩, ⟨89, true, (705969/1000000)⟩, ⟨18, true, (391077/1000000)⟩, ⟨15, true, (293937/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 76, [15, 119, 106], ⟨129, true, (91869/250000)⟩⟩, ⟨.polynomial 112, [19, 67, 12], ⟨278, true, (93831/250000)⟩⟩, ⟨.polynomial 77, [64, 38, 24], ⟨347, true, (347267/1000000)⟩⟩, ⟨.polynomial 78, [68, 28, 110], ⟨138, true, (187061/500000)⟩⟩, ⟨.polynomial 113, [87, 39, 110], ⟨139, true, (434637/1000000)⟩⟩, ⟨.polynomial 79, [41, 30, 16], ⟨378, true, (173651/500000)⟩⟩, ⟨.polynomial 80, [31, 120, 64], ⟨389, true, (413253/1000000)⟩⟩, ⟨.polynomial 3, [28, 118, 116], ⟨145, true, (375297/1000000)⟩⟩]
def state29 : List Endpoint := [⟨145, true, (375297/1000000)⟩, ⟨389, true, (413253/1000000)⟩, ⟨378, true, (173651/500000)⟩, ⟨139, true, (434637/1000000)⟩, ⟨138, true, (187061/500000)⟩, ⟨347, true, (347267/1000000)⟩, ⟨278, true, (93831/250000)⟩, ⟨129, true, (91869/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨145, true, (375297/1000000)⟩, ⟨389, true, (413253/1000000)⟩, ⟨378, true, (173651/500000)⟩, ⟨139, true, (434637/1000000)⟩, ⟨138, true, (187061/500000)⟩, ⟨347, true, (347267/1000000)⟩, ⟨278, true, (93831/250000)⟩, ⟨129, true, (91869/250000)⟩, ⟨128, true, (428829/1000000)⟩, ⟨125, true, (475849/1000000)⟩, ⟨249, true, (491827/1000000)⟩, ⟨247, true, (384573/1000000)⟩, ⟨245, true, (353057/1000000)⟩, ⟨89, true, (705969/1000000)⟩, ⟨18, true, (391077/1000000)⟩, ⟨15, true, (293937/1000000)⟩, ⟨49, true, (251023/500000)⟩, ⟨39, true, (297607/500000)⟩, ⟨24, true, (370807/1000000)⟩, ⟨678, true, (4457/40000)⟩, ⟨78, true, (24677/62500)⟩, ⟨37, true, (357903/1000000)⟩, ⟨347, false, (477927/1000000)⟩, ⟨267, true, (148533/1000000)⟩, ⟨126, true, (220463/1000000)⟩, ⟨567, true, (31611/200000)⟩, ⟨467, true, (447/3125)⟩, ⟨456, true, (167057/1000000)⟩, ⟨679, true, (109619/1000000)⟩, ⟨368, true, (64541/500000)⟩, ⟨236, true, (25993/250000)⟩, ⟨469, true, (3237/15625)⟩, ⟨167, true, (1706/15625)⟩, ⟨789, true, (218137/1000000)⟩, ⟨478, true, (237/1600)⟩, ⟨367, true, (21359/200000)⟩, ⟨357, true, (249313/1000000)⟩, ⟨78, false, (499183/1000000)⟩, ⟨47, false, (213059/500000)⟩, ⟨134, false, (78933/125000)⟩, ⟨13, true, (292197/1000000)⟩, ⟨146, true, (179583/1000000)⟩, ⟨358, true, (16929/100000)⟩, ⟨58, true, (485279/1000000)⟩, ⟨38, true, (84903/500000)⟩, ⟨29, true, (50799/125000)⟩, ⟨178, true, (16427/125000)⟩, ⟨45, true, (321087/1000000)⟩, ⟨27, true, (27549/125000)⟩, ⟨589, true, (62053/500000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 30, 31, 32, 33, 35, 37, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 60, 63, 65, 67, 68, 72, 75, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 81, [82, 25, 32], ⟨156, true, (360239/1000000)⟩⟩, ⟨.polynomial 114, [33, 80, 29], ⟨169, true, (311803/1000000)⟩⟩, ⟨.polynomial 82, [48, 81, 35], ⟨189, true, (442553/1000000)⟩⟩, ⟨.polynomial 83, [108, 103, 48, 107, 77], ⟨25, true, (162539/500000)⟩⟩, ⟨.polynomial 6, [109, 17, 49, 48, 78], ⟨28, true, (171461/1000000)⟩⟩, ⟨.polynomial 115, [110, 60, 23, 101, 82], ⟨234, true, (103447/1000000)⟩⟩, ⟨.polynomial 10, [111, 48, 110, 102, 81], ⟨235, true, (37847/250000)⟩⟩, ⟨.polynomial 84, [112, 11, 47, 103, 82], ⟨123, true, (8593/62500)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (8593/62500)⟩, ⟨235, true, (37847/250000)⟩, ⟨234, true, (103447/1000000)⟩, ⟨28, true, (171461/1000000)⟩, ⟨25, true, (162539/500000)⟩, ⟨189, true, (442553/1000000)⟩, ⟨169, true, (311803/1000000)⟩, ⟨156, true, (360239/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [113, 9, 25, 104, 83], ⟨239, true, (26011/125000)⟩⟩, ⟨.polynomial 86, [49, 9, 24, 99, 74], ⟨14, true, (153181/500000)⟩⟩, ⟨.polynomial 87, [0, 92, 25, 94, 71], ⟨17, true, (55703/500000)⟩⟩, ⟨.polynomial 16, [106, 93, 20, 95, 72], ⟨127, true, (36403/200000)⟩⟩, ⟨.polynomial 116, [32, 104, 109, 18, 70], ⟨789, true, (228937/1000000)⟩⟩, ⟨.polynomial 19, [115, 62, 26, 99, 85], ⟨489, true, (119103/1000000)⟩⟩, ⟨.polynomial 117, [31, 106, 111, 5, 90], ⟨379, true, (37439/250000)⟩⟩, ⟨.polynomial 20, [60, 100, 115, 25, 88], ⟨259, true, (111739/500000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (111739/500000)⟩, ⟨379, true, (37439/250000)⟩, ⟨489, true, (119103/1000000)⟩, ⟨789, true, (228937/1000000)⟩, ⟨127, true, (36403/200000)⟩, ⟨17, true, (55703/500000)⟩, ⟨14, true, (153181/500000)⟩, ⟨239, true, (26011/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [32, 108, 113, 26, 92], ⟨479, true, (46321/250000)⟩⟩, ⟨.polynomial 118, [117, 109, 114, 1, 93], ⟨579, true, (3747/40000)⟩⟩, ⟨.polynomial 89, [35, 67, 118, 19, 89], ⟨359, true, (112337/500000)⟩⟩, ⟨.polynomial 90, [31, 116, 104, 67, 29, 120, 57], ⟨259, true, (46499/200000)⟩⟩, ⟨.polynomial 119, [106, 117, 6, 121, 105, 40, 58], ⟨589, true, (132463/1000000)⟩⟩, ⟨.polynomial 91, [55, 51, 23, 115, 110, 44, 43], ⟨268, true, (128709/1000000)⟩⟩, ⟨.polynomial 120, [65, 114, 1, 70, 122, 28, 93], ⟨257, true, (106323/500000)⟩⟩, ⟨.polynomial 25, [23, 115, 105, 33, 107, 3, 91], ⟨457, true, (200937/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (200937/1000000)⟩, ⟨257, true, (106323/500000)⟩, ⟨268, true, (128709/1000000)⟩, ⟨589, true, (132463/1000000)⟩, ⟨259, true, (46499/200000)⟩, ⟨359, true, (112337/500000)⟩, ⟨579, true, (3747/40000)⟩, ⟨479, true, (46321/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [19, 111, 37, 54, 69, 53, 91], ⟨36, true, (90381/500000)⟩⟩, ⟨.polynomial 92, [33, 112, 22, 55, 32, 54, 92], ⟨136, true, (169957/1000000)⟩⟩, ⟨.polynomial 94, [73, 61, 53, 47, 129, 62, 48], ⟨56, true, (49073/200000)⟩⟩, ⟨.polynomial 29, [107, 44, 125, 30, 41, 114, 89], ⟨16, true, (10779/50000)⟩⟩, ⟨.polynomial 95, [47, 45, 48, 115, 126, 13, 90], ⟨67, true, (190819/1000000)⟩⟩, ⟨.polynomial 31, [121, 19, 126, 124, 74, 113, 89], ⟨27, true, (3571/15625)⟩⟩, ⟨.polynomial 31, [122, 20, 127, 125, 75, 114, 88], ⟨149, true, (361967/1000000)⟩⟩, ⟨.polynomial 31, [89, 91, 123, 21, 76, 115, 126], ⟨79, false, (175739/1000000)⟩⟩]
def state33 : List Endpoint := [⟨79, false, (175739/1000000)⟩, ⟨149, true, (361967/1000000)⟩, ⟨27, true, (3571/15625)⟩, ⟨67, true, (190819/1000000)⟩, ⟨16, true, (10779/50000)⟩, ⟨56, true, (49073/200000)⟩, ⟨136, true, (169957/1000000)⟩, ⟨36, true, (90381/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 96, [62, 1, 119, 127, 23, 73, 71], ⟨269, true, (9657/50000)⟩⟩, ⟨.polynomial 35, [137, 117, 48, 38, 73, 9, 98], ⟨47, true, (127467/500000)⟩⟩, ⟨.polynomial 36, [136, 32, 20, 6, 50, 114, 105], ⟨146, true, (23659/125000)⟩⟩, ⟨.polynomial 98, [53, 117, 47, 24, 31, 119, 88], ⟨45, true, (344717/1000000)⟩⟩, ⟨.polynomial 37, [138, 115, 22, 25, 49, 120, 109], ⟨178, true, (133911/1000000)⟩⟩, ⟨.polynomial 38, [129, 135, 134, 15, 82, 56, 95], ⟨689, true, (210643/1000000)⟩⟩, ⟨.polynomial 39, [129, 118, 38, 67, 126, 121, 77], ⟨568, true, (36781/200000)⟩⟩, ⟨.polynomial 121, [33, 58, 133, 41, 69, 73, 91], ⟨346, true, (51541/500000)⟩⟩]
def state34 : List Endpoint := [⟨346, true, (51541/500000)⟩, ⟨568, true, (36781/200000)⟩, ⟨689, true, (210643/1000000)⟩, ⟨178, true, (133911/1000000)⟩, ⟨45, true, (344717/1000000)⟩, ⟨146, true, (23659/125000)⟩, ⟨47, true, (127467/500000)⟩, ⟨269, true, (9657/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨346, true, (51541/500000)⟩, ⟨568, true, (36781/200000)⟩, ⟨689, true, (210643/1000000)⟩, ⟨178, true, (133911/1000000)⟩, ⟨45, true, (344717/1000000)⟩, ⟨146, true, (23659/125000)⟩, ⟨47, true, (127467/500000)⟩, ⟨269, true, (9657/50000)⟩, ⟨79, false, (175739/1000000)⟩, ⟨27, true, (3571/15625)⟩, ⟨67, true, (190819/1000000)⟩, ⟨16, true, (10779/50000)⟩, ⟨56, true, (49073/200000)⟩, ⟨136, true, (169957/1000000)⟩, ⟨36, true, (90381/500000)⟩, ⟨457, true, (200937/1000000)⟩, ⟨257, true, (106323/500000)⟩, ⟨268, true, (128709/1000000)⟩, ⟨589, true, (132463/1000000)⟩, ⟨259, true, (46499/200000)⟩, ⟨359, true, (112337/500000)⟩, ⟨579, true, (3747/40000)⟩, ⟨479, true, (46321/250000)⟩, ⟨379, true, (37439/250000)⟩, ⟨489, true, (119103/1000000)⟩, ⟨789, true, (228937/1000000)⟩, ⟨127, true, (36403/200000)⟩, ⟨17, true, (55703/500000)⟩, ⟨14, true, (153181/500000)⟩, ⟨239, true, (26011/125000)⟩, ⟨123, true, (8593/62500)⟩, ⟨235, true, (37847/250000)⟩, ⟨28, true, (171461/1000000)⟩, ⟨156, true, (360239/1000000)⟩, ⟨378, true, (173651/500000)⟩, ⟨247, true, (384573/1000000)⟩, ⟨245, true, (353057/1000000)⟩, ⟨24, true, (370807/1000000)⟩, ⟨678, true, (4457/40000)⟩, ⟨37, true, (357903/1000000)⟩, ⟨347, false, (477927/1000000)⟩, ⟨267, true, (148533/1000000)⟩, ⟨126, true, (220463/1000000)⟩, ⟨467, true, (447/3125)⟩, ⟨679, true, (109619/1000000)⟩, ⟨368, true, (64541/500000)⟩, ⟨236, true, (25993/250000)⟩, ⟨469, true, (3237/15625)⟩, ⟨367, true, (21359/200000)⟩, ⟨78, false, (499183/1000000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨258, false, (17506342729/25000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 39, 42, 51, 52, 58, 59, 61, 62, 63, 64, 66, 68, 69, 70, 71, 75, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 145] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 122, [37, 21, 36, 97, 4, 92, 51], ⟨25, true, (5289/15625)⟩⟩, ⟨.polynomial 43, [10, 98, 93], ⟨29, true, (25909/62500)⟩⟩, ⟨.polynomial 99, [16, 104, 2], ⟨34, true, (94211/250000)⟩⟩, ⟨.polynomial 100, [42, 52, 37], ⟨38, true, (103011/500000)⟩⟩, ⟨.polynomial 101, [43, 101, 27], ⟨39, true, (600659/1000000)⟩⟩, ⟨.polynomial 44, [11, 102, 27], ⟨49, true, (266609/500000)⟩⟩, ⟨.polynomial 102, [106, 33, 88], ⟨15, true, (148703/500000)⟩⟩, ⟨.polynomial 103, [19, 105, 8], ⟨58, true, (52227/100000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (52227/100000)⟩, ⟨15, true, (148703/500000)⟩, ⟨49, true, (266609/500000)⟩, ⟨39, true, (600659/1000000)⟩, ⟨38, true, (103011/500000)⟩, ⟨34, true, (94211/250000)⟩, ⟨29, true, (25909/62500)⟩, ⟨25, true, (5289/15625)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 123, [108, 105, 29], ⟨59, true, (11187/40000)⟩⟩, ⟨.polynomial 45, [20, 107, 89], ⟨18, true, (20079/50000)⟩⟩, ⟨.polynomial 46, [20, 108, 48], ⟨78, true, (98811/250000)⟩⟩, ⟨.polynomial 47, [21, 108, 55], ⟨69, true, (196719/500000)⟩⟩, ⟨.polynomial 48, [110, 83, 14], ⟨69, false, (538317/1000000)⟩⟩, ⟨.polynomial 124, [2, 110, 38], ⟨89, true, (717181/1000000)⟩⟩, ⟨.polynomial 104, [108, 21, 61], ⟨249, true, (123327/250000)⟩⟩, ⟨.polynomial 50, [31, 41, 97], ⟨125, true, (487661/1000000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (487661/1000000)⟩, ⟨249, true, (123327/250000)⟩, ⟨89, true, (717181/1000000)⟩, ⟨69, false, (538317/1000000)⟩, ⟨69, true, (196719/500000)⟩, ⟨78, true, (98811/250000)⟩, ⟨18, true, (20079/50000)⟩, ⟨59, true, (11187/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [58, 33, 96], ⟨128, true, (110543/250000)⟩⟩, ⟨.polynomial 105, [70, 69, 20], ⟨128, false, (742487/1000000)⟩⟩, ⟨.polynomial 52, [44, 110, 97], ⟨129, true, (73603/200000)⟩⟩, ⟨.polynomial 125, [60, 36, 57], ⟨278, true, (388667/1000000)⟩⟩, ⟨.polynomial 53, [37, 27, 22], ⟨289, true, (133123/250000)⟩⟩, ⟨.polynomial 126, [21, 69, 64], ⟨347, true, (352917/1000000)⟩⟩, ⟨.polynomial 107, [67, 109, 24], ⟨389, true, (17309/40000)⟩⟩, ⟨.polynomial 58, [38, 107, 105], ⟨145, true, (386937/1000000)⟩⟩]
def state37 : List Endpoint := [⟨145, true, (386937/1000000)⟩, ⟨389, true, (17309/40000)⟩, ⟨347, true, (352917/1000000)⟩, ⟨289, true, (133123/250000)⟩, ⟨278, true, (388667/1000000)⟩, ⟨129, true, (73603/200000)⟩, ⟨128, false, (742487/1000000)⟩, ⟨128, true, (110543/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 61, [22, 11], ⟨26, true, (39281/200000)⟩⟩, ⟨.polynomial 62, [13, 101], ⟨269, true, (100791/500000)⟩⟩, ⟨.polynomial 66, [19], ⟨13, true, (148703/500000)⟩⟩, ⟨.polynomial 67, [3], ⟨134, false, (613063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [106, 122, 130, 3, 55, 54, 112], ⟨167, true, (110339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [105, 121, 126, 38, 66, 102], ⟨47, false, (84403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [106, 122, 127, 39, 62, 101], ⟨78, false, (124017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [107, 123, 128, 40, 134, 62, 51], ⟨357, true, (130979/500000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (130979/500000)⟩, ⟨78, false, (124017/250000)⟩, ⟨47, false, (84403/200000)⟩, ⟨167, true, (110339/1000000)⟩, ⟨134, false, (613063/1000000)⟩, ⟨13, true, (148703/500000)⟩, ⟨269, true, (100791/500000)⟩, ⟨26, true, (39281/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [108, 124, 129, 41, 46, 78, 119], ⟨367, true, (55703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [109, 125, 130, 42, 28, 62], ⟨379, true, (37693/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [110, 126, 131, 43, 135, 89, 58], ⟨478, true, (149427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [111, 127, 132, 44, 29, 20], ⟨479, true, (191371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [112, 128, 133, 45, 27, 55], ⟨579, true, (47741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 1,8, true⟩, [113, 129, 134, 46, 27, 20, 96], ⟨178, false, (65527/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [114, 130, 135, 47, 24, 17], ⟨789, true, (58243/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [8, 77, 137, 49, 47, 110], ⟨69, false, (527943/1000000)⟩⟩]
def state39 : List Endpoint := [⟨69, false, (527943/1000000)⟩, ⟨789, true, (58243/250000)⟩, ⟨178, false, (65527/250000)⟩, ⟨579, true, (47741/500000)⟩, ⟨479, true, (191371/1000000)⟩, ⟨478, true, (149427/1000000)⟩, ⟨379, true, (37693/250000)⟩, ⟨367, true, (55703/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [9, 78, 138, 50, 34, 4, 64], ⟨469, true, (56417/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [10, 79, 139, 51, 32, 4, 59], ⟨569, true, (151079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [113, 44, 30, 140, 146, 138, 71], ⟨236, true, (6607/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [114, 4, 140, 32, 147, 139, 72], ⟨237, true, (73513/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,8, true⟩, [115, 5, 141, 33, 119, 106], ⟨378, false, (500371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [115, 4, 19, 139, 141, 134, 22], ⟨368, true, (33059/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [115, 47, 63, 139, 138, 9, 7], ⟨679, true, (22409/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [29, 127, 64, 89, 83, 23, 133], ⟨456, true, (88263/500000)⟩⟩]
def state40 : List Endpoint := [⟨456, true, (88263/500000)⟩, ⟨679, true, (22409/200000)⟩, ⟨368, true, (33059/250000)⟩, ⟨378, false, (500371/1000000)⟩, ⟨237, true, (73513/500000)⟩, ⟨236, true, (6607/62500)⟩, ⟨569, true, (151079/1000000)⟩, ⟨469, true, (56417/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨456, true, (88263/500000)⟩, ⟨679, true, (22409/200000)⟩, ⟨368, true, (33059/250000)⟩, ⟨378, false, (500371/1000000)⟩, ⟨237, true, (73513/500000)⟩, ⟨236, true, (6607/62500)⟩, ⟨569, true, (151079/1000000)⟩, ⟨469, true, (56417/250000)⟩, ⟨69, false, (527943/1000000)⟩, ⟨789, true, (58243/250000)⟩, ⟨178, false, (65527/250000)⟩, ⟨579, true, (47741/500000)⟩, ⟨479, true, (191371/1000000)⟩, ⟨478, true, (149427/1000000)⟩, ⟨379, true, (37693/250000)⟩, ⟨367, true, (55703/500000)⟩, ⟨357, true, (130979/500000)⟩, ⟨78, false, (124017/250000)⟩, ⟨47, false, (84403/200000)⟩, ⟨167, true, (110339/1000000)⟩, ⟨134, false, (613063/1000000)⟩, ⟨13, true, (148703/500000)⟩, ⟨269, true, (100791/500000)⟩, ⟨26, true, (39281/200000)⟩, ⟨145, true, (386937/1000000)⟩, ⟨347, true, (352917/1000000)⟩, ⟨278, true, (388667/1000000)⟩, ⟨129, true, (73603/200000)⟩, ⟨128, false, (742487/1000000)⟩, ⟨128, true, (110543/250000)⟩, ⟨125, true, (487661/1000000)⟩, ⟨89, true, (717181/1000000)⟩, ⟨69, true, (196719/500000)⟩, ⟨18, true, (20079/50000)⟩, ⟨58, true, (52227/100000)⟩, ⟨15, true, (148703/500000)⟩, ⟨39, true, (600659/1000000)⟩, ⟨38, true, (103011/500000)⟩, ⟨34, true, (94211/250000)⟩, ⟨29, true, (25909/62500)⟩, ⟨25, true, (5289/15625)⟩, ⟨346, true, (51541/500000)⟩, ⟨689, true, (210643/1000000)⟩, ⟨178, true, (133911/1000000)⟩, ⟨45, true, (344717/1000000)⟩, ⟨146, true, (23659/125000)⟩, ⟨47, true, (127467/500000)⟩, ⟨27, true, (3571/15625)⟩, ⟨136, true, (169957/1000000)⟩, ⟨457, true, (200937/1000000)⟩, ⟨257, true, (106323/500000)⟩, ⟨268, true, (128709/1000000)⟩, ⟨589, true, (132463/1000000)⟩, ⟨127, true, (36403/200000)⟩, ⟨17, true, (55703/500000)⟩, ⟨14, true, (153181/500000)⟩, ⟨123, true, (8593/62500)⟩, ⟨156, true, (360239/1000000)⟩, ⟨247, true, (384573/1000000)⟩, ⟨678, true, (4457/40000)⟩, ⟨347, false, (477927/1000000)⟩, ⟨126, true, (220463/1000000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨345, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252459907321/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 34, 36, 38, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 57, 61, 63, 64, 65, 66, 74, 75, 76, 78, 81, 83, 86, 88, 90, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [28, 91, 51, 61, 58, 95, 13], ⟨467, true, (5851/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [81, 91, 104, 54, 105, 58, 7], ⟨567, true, (40651/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 1, 17, 43, 22, 97], ⟨146, false, (317869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [63, 2, 18, 44, 79, 100, 65], ⟨568, false, (165427/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [79, 95, 6, 52, 29, 99, 17], ⟨467, true, (36723/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [8, 64, 7, 20, 26, 59, 38], ⟨16, true, (217431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [80, 48, 104, 8, 62, 35, 33], ⟨126, true, (46689/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [81, 49, 105, 9, 11, 33, 110], ⟨267, true, (156423/1000000)⟩⟩]
def state41 : List Endpoint := [⟨267, true, (156423/1000000)⟩, ⟨126, true, (46689/200000)⟩, ⟨16, true, (217431/1000000)⟩, ⟨467, true, (36723/250000)⟩, ⟨568, false, (165427/500000)⟩, ⟨146, false, (317869/1000000)⟩, ⟨567, true, (40651/250000)⟩, ⟨467, true, (5851/40000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [81, 101, 103, 57, 63, 43], ⟨17, true, (112049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [82, 102, 104, 58, 115, 39], ⟨127, true, (184207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [83, 103, 105, 59, 88, 30], ⟨347, false, (116589/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [83, 101, 23, 106, 49, 32, 47], ⟨37, true, (369233/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [84, 102, 24, 107, 125, 6, 44], ⟨67, true, (98723/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [85, 103, 25, 108, 125, 46, 44], ⟨78, true, (51073/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [86, 104, 26, 109, 108, 105, 56], ⟨678, true, (2877/25000)⟩⟩, ⟨.polynomial 0, [38, 128, 120], ⟨24, true, (76481/200000)⟩⟩]
def state42 : List Endpoint := [⟨24, true, (76481/200000)⟩, ⟨678, true, (2877/25000)⟩, ⟨78, true, (51073/125000)⟩, ⟨67, true, (98723/500000)⟩, ⟨37, true, (369233/1000000)⟩, ⟨347, false, (116589/250000)⟩, ⟨127, true, (184207/1000000)⟩, ⟨17, true, (112049/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [4, 124, 30], ⟨39, true, (122601/200000)⟩⟩, ⟨.polynomial 69, [63, 125, 29], ⟨49, true, (107861/200000)⟩⟩, ⟨.polynomial 70, [129, 9, 111], ⟨15, true, (298049/1000000)⟩⟩, ⟨.polynomial 127, [130, 127, 30], ⟨59, true, (140741/500000)⟩⟩, ⟨.polynomial 71, [14, 129, 111], ⟨18, true, (403431/1000000)⟩⟩, ⟨.polynomial 128, [8, 129, 22], ⟨69, true, (402491/1000000)⟩⟩, ⟨.polynomial 129, [39, 131, 7], ⟨67, false, (71997/250000)⟩⟩, ⟨.polynomial 110, [9, 131, 32], ⟨89, true, (183639/250000)⟩⟩]
def state43 : List Endpoint := [⟨89, true, (183639/250000)⟩, ⟨67, false, (71997/250000)⟩, ⟨69, true, (402491/1000000)⟩, ⟨18, true, (403431/1000000)⟩, ⟨59, true, (140741/500000)⟩, ⟨15, true, (298049/1000000)⟩, ⟨49, true, (107861/200000)⟩, ⟨39, true, (122601/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨89, true, (183639/250000)⟩, ⟨67, false, (71997/250000)⟩, ⟨69, true, (402491/1000000)⟩, ⟨18, true, (403431/1000000)⟩, ⟨59, true, (140741/500000)⟩, ⟨15, true, (298049/1000000)⟩, ⟨49, true, (107861/200000)⟩, ⟨39, true, (122601/200000)⟩, ⟨24, true, (76481/200000)⟩, ⟨678, true, (2877/25000)⟩, ⟨78, true, (51073/125000)⟩, ⟨37, true, (369233/1000000)⟩, ⟨347, false, (116589/250000)⟩, ⟨127, true, (184207/1000000)⟩, ⟨267, true, (156423/1000000)⟩, ⟨126, true, (46689/200000)⟩, ⟨467, true, (36723/250000)⟩, ⟨568, false, (165427/500000)⟩, ⟨146, false, (317869/1000000)⟩, ⟨567, true, (40651/250000)⟩, ⟨456, true, (88263/500000)⟩, ⟨679, true, (22409/200000)⟩, ⟨368, true, (33059/250000)⟩, ⟨236, true, (6607/62500)⟩, ⟨469, true, (56417/250000)⟩, ⟨69, false, (527943/1000000)⟩, ⟨789, true, (58243/250000)⟩, ⟨178, false, (65527/250000)⟩, ⟨479, true, (191371/1000000)⟩, ⟨478, true, (149427/1000000)⟩, ⟨379, true, (37693/250000)⟩, ⟨367, true, (55703/500000)⟩, ⟨357, true, (130979/500000)⟩, ⟨78, false, (124017/250000)⟩, ⟨47, false, (84403/200000)⟩, ⟨167, true, (110339/1000000)⟩, ⟨134, false, (613063/1000000)⟩, ⟨13, true, (148703/500000)⟩, ⟨269, true, (100791/500000)⟩, ⟨145, true, (386937/1000000)⟩, ⟨58, true, (52227/100000)⟩, ⟨38, true, (103011/500000)⟩, ⟨29, true, (25909/62500)⟩, ⟨25, true, (5289/15625)⟩, ⟨346, true, (51541/500000)⟩, ⟨689, true, (210643/1000000)⟩, ⟨178, true, (133911/1000000)⟩, ⟨45, true, (344717/1000000)⟩, ⟨146, true, (23659/125000)⟩, ⟨27, true, (3571/15625)⟩, ⟨136, true, (169957/1000000)⟩, ⟨257, true, (106323/500000)⟩, ⟨268, true, (128709/1000000)⟩, ⟨589, true, (132463/1000000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨135, false, (836591/1000000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 58, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [96, 95, 20], ⟨245, true, (181263/500000)⟩⟩, ⟨.polynomial 130, [97, 16, 49], ⟨124, true, (515717/1000000)⟩⟩, ⟨.polynomial 111, [98, 16, 18], ⟨247, true, (79263/200000)⟩⟩, ⟨.polynomial 73, [99, 41, 27], ⟨249, true, (2081/4000)⟩⟩, ⟨.polynomial 74, [55, 17, 88], ⟨125, true, (489853/1000000)⟩⟩, ⟨.polynomial 75, [20, 57, 87], ⟨128, true, (227577/500000)⟩⟩, ⟨.polynomial 76, [19, 100, 87], ⟨129, true, (370207/1000000)⟩⟩, ⟨.polynomial 112, [21, 59, 16], ⟨278, true, (100053/250000)⟩⟩]
def state44 : List Endpoint := [⟨278, true, (100053/250000)⟩, ⟨129, true, (370207/1000000)⟩, ⟨128, true, (227577/500000)⟩, ⟨125, true, (489853/1000000)⟩, ⟨249, true, (2081/4000)⟩, ⟨247, true, (79263/200000)⟩, ⟨124, true, (515717/1000000)⟩, ⟨245, true, (181263/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 131, [60, 46, 53], ⟨289, true, (270467/500000)⟩⟩, ⟨.polynomial 77, [53, 40, 25], ⟨347, true, (18069/50000)⟩⟩, ⟨.polynomial 78, [60, 32, 92], ⟨138, true, (395193/1000000)⟩⟩, ⟨.polynomial 113, [71, 41, 92], ⟨139, true, (220549/500000)⟩⟩, ⟨.polynomial 79, [43, 34, 21], ⟨378, true, (179361/500000)⟩⟩, ⟨.polynomial 80, [35, 102, 58], ⟨389, true, (435879/1000000)⟩⟩, ⟨.polynomial 4, [100, 42, 95], ⟨149, true, (377371/1000000)⟩⟩, ⟨.polynomial 81, [99, 34, 50], ⟨156, true, (365943/1000000)⟩⟩]
def state45 : List Endpoint := [⟨156, true, (365943/1000000)⟩, ⟨149, true, (377371/1000000)⟩, ⟨389, true, (435879/1000000)⟩, ⟨378, true, (179361/500000)⟩, ⟨139, true, (220549/500000)⟩, ⟨138, true, (395193/1000000)⟩, ⟨347, true, (18069/50000)⟩, ⟨289, true, (270467/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 114, [51, 97, 37], ⟨169, true, (39423/125000)⟩⟩, ⟨.polynomial 82, [63, 98, 43], ⟨189, true, (459883/1000000)⟩⟩, ⟨.polynomial 6, [123, 18, 60, 59, 94], ⟨28, true, (48931/250000)⟩⟩, ⟨.polynomial 115, [124, 78, 27, 116, 98], ⟨234, true, (52941/500000)⟩⟩, ⟨.polynomial 84, [125, 9, 57, 117, 97], ⟨123, true, (142911/1000000)⟩⟩, ⟨.polynomial 11, [126, 7, 28, 118, 98], ⟨239, true, (216427/1000000)⟩⟩, ⟨.polynomial 86, [59, 61, 27, 114, 91], ⟨14, true, (315289/1000000)⟩⟩, ⟨.polynomial 87, [0, 107, 28, 109, 88], ⟨17, true, (56913/500000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (56913/500000)⟩, ⟨14, true, (315289/1000000)⟩, ⟨239, true, (216427/1000000)⟩, ⟨123, true, (142911/1000000)⟩, ⟨234, true, (52941/500000)⟩, ⟨28, true, (48931/250000)⟩, ⟨189, true, (459883/1000000)⟩, ⟨169, true, (39423/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [22, 108, 19, 110, 89], ⟨127, true, (93309/500000)⟩⟩, ⟨.polynomial 116, [35, 119, 123, 17, 87], ⟨789, true, (240423/1000000)⟩⟩, ⟨.polynomial 19, [128, 79, 26, 114, 100], ⟨489, true, (12503/100000)⟩⟩, ⟨.polynomial 117, [34, 121, 125, 5, 105], ⟨379, true, (38657/250000)⟩⟩, ⟨.polynomial 20, [70, 115, 32, 24, 103], ⟨259, true, (11811/50000)⟩⟩, ⟨.polynomial 21, [35, 123, 127, 25, 107], ⟨479, true, (197529/1000000)⟩⟩, ⟨.polynomial 118, [34, 124, 128, 1, 108], ⟨579, true, (96513/1000000)⟩⟩, ⟨.polynomial 132, [73, 84, 35, 22, 104], ⟨259, true, (123031/500000)⟩⟩]
def state47 : List Endpoint := [⟨259, true, (123031/500000)⟩, ⟨579, true, (96513/1000000)⟩, ⟨479, true, (197529/1000000)⟩, ⟨259, true, (11811/50000)⟩, ⟨379, true, (38657/250000)⟩, ⟨489, true, (12503/100000)⟩, ⟨789, true, (240423/1000000)⟩, ⟨127, true, (93309/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 133, [34, 126, 130, 70, 110], ⟨679, true, (22523/200000)⟩⟩, ⟨.polynomial 119, [121, 131, 6, 134, 120, 43, 67], ⟨589, true, (138087/1000000)⟩⟩, ⟨.polynomial 91, [63, 57, 21, 130, 125, 48, 46], ⟨268, true, (136601/1000000)⟩⟩, ⟨.polynomial 120, [75, 129, 1, 84, 39, 27, 108], ⟨257, true, (28621/125000)⟩⟩, ⟨.polynomial 25, [75, 130, 120, 32, 122, 4, 107], ⟨457, true, (210737/1000000)⟩⟩, ⟨.polynomial 134, [84, 26, 125, 74, 139, 127, 73], ⟨58, true, (524177/1000000)⟩⟩, ⟨.polynomial 26, [19, 127, 38, 61, 80, 60, 108], ⟨36, true, (3001/15625)⟩⟩, ⟨.polynomial 92, [33, 128, 21, 62, 32, 61, 109], ⟨136, true, (178333/1000000)⟩⟩]
def state48 : List Endpoint := [⟨136, true, (178333/1000000)⟩, ⟨36, true, (3001/15625)⟩, ⟨58, true, (524177/1000000)⟩, ⟨457, true, (210737/1000000)⟩, ⟨257, true, (28621/125000)⟩, ⟨268, true, (136601/1000000)⟩, ⟨589, true, (138087/1000000)⟩, ⟨679, true, (22523/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 94, [87, 71, 60, 51, 143, 72, 52], ⟨56, true, (5487/20000)⟩⟩, ⟨.polynomial 135, [3, 13, 7, 52, 45, 28, 114], ⟨357, true, (1107/4000)⟩⟩, ⟨.polynomial 29, [124, 49, 141, 30, 45, 131, 108], ⟨16, true, (110567/500000)⟩⟩, ⟨.polynomial 95, [52, 50, 53, 132, 142, 15, 109], ⟨67, true, (100267/500000)⟩⟩, ⟨.polynomial 31, [138, 21, 142, 42, 86, 130, 108], ⟨27, true, (14611/62500)⟩⟩, ⟨.polynomial 31, [107, 109, 139, 22, 87, 131, 43], ⟨79, false, (8449/50000)⟩⟩, ⟨.polynomial 96, [69, 31, 135, 44, 24, 94, 82], ⟨269, true, (210121/1000000)⟩⟩, ⟨.polynomial 35, [151, 133, 52, 37, 84, 10, 116], ⟨47, true, (66601/250000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (66601/250000)⟩, ⟨269, true, (210121/1000000)⟩, ⟨79, false, (8449/50000)⟩, ⟨27, true, (14611/62500)⟩, ⟨67, true, (100267/500000)⟩, ⟨16, true, (110567/500000)⟩, ⟨357, true, (1107/4000)⟩, ⟨56, true, (5487/20000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨47, true, (66601/250000)⟩, ⟨269, true, (210121/1000000)⟩, ⟨79, false, (8449/50000)⟩, ⟨27, true, (14611/62500)⟩, ⟨67, true, (100267/500000)⟩, ⟨16, true, (110567/500000)⟩, ⟨357, true, (1107/4000)⟩, ⟨56, true, (5487/20000)⟩, ⟨136, true, (178333/1000000)⟩, ⟨36, true, (3001/15625)⟩, ⟨457, true, (210737/1000000)⟩, ⟨257, true, (28621/125000)⟩, ⟨268, true, (136601/1000000)⟩, ⟨589, true, (138087/1000000)⟩, ⟨679, true, (22523/200000)⟩, ⟨259, true, (123031/500000)⟩, ⟨579, true, (96513/1000000)⟩, ⟨479, true, (197529/1000000)⟩, ⟨379, true, (38657/250000)⟩, ⟨489, true, (12503/100000)⟩, ⟨789, true, (240423/1000000)⟩, ⟨127, true, (93309/500000)⟩, ⟨17, true, (56913/500000)⟩, ⟨14, true, (315289/1000000)⟩, ⟨239, true, (216427/1000000)⟩, ⟨123, true, (142911/1000000)⟩, ⟨234, true, (52941/500000)⟩, ⟨28, true, (48931/250000)⟩, ⟨169, true, (39423/125000)⟩, ⟨156, true, (365943/1000000)⟩, ⟨378, true, (179361/500000)⟩, ⟨247, true, (79263/200000)⟩, ⟨245, true, (181263/500000)⟩, ⟨89, true, (183639/250000)⟩, ⟨67, false, (71997/250000)⟩, ⟨49, true, (107861/200000)⟩, ⟨24, true, (76481/200000)⟩, ⟨678, true, (2877/25000)⟩, ⟨37, true, (369233/1000000)⟩, ⟨347, false, (116589/250000)⟩, ⟨126, true, (46689/200000)⟩, ⟨467, true, (36723/250000)⟩, ⟨568, false, (165427/500000)⟩, ⟨146, false, (317869/1000000)⟩, ⟨368, true, (33059/250000)⟩, ⟨236, true, (6607/62500)⟩, ⟨469, true, (56417/250000)⟩, ⟨69, false, (527943/1000000)⟩, ⟨178, false, (65527/250000)⟩, ⟨478, true, (149427/1000000)⟩, ⟨367, true, (55703/500000)⟩, ⟨78, false, (124017/250000)⟩, ⟨134, false, (613063/1000000)⟩, ⟨145, true, (386937/1000000)⟩, ⟨29, true, (25909/62500)⟩, ⟨25, true, (5289/15625)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨137, true, (98663/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (70549/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨345, true, (163409/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 45, 47, 48, 49, 54, 56, 57, 59, 60, 63, 64, 65, 66, 70, 71, 72, 73, 75, 77, 79, 81, 84, 87, 90, 91, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 36, [103, 28, 19, 5, 35, 83, 74], ⟨146, true, (49229/250000)⟩⟩, ⟨.polynomial 136, [95, 84, 90, 9, 93, 30, 44], ⟨358, true, (207049/1000000)⟩⟩, ⟨.polynomial 98, [38, 87, 34, 24, 57, 89, 61], ⟨45, true, (179413/500000)⟩⟩, ⟨.polynomial 37, [106, 85, 22, 25, 36, 90, 79], ⟨178, true, (27707/200000)⟩⟩, ⟨.polynomial 137, [93, 66, 2, 91, 96, 89, 52], ⟨345, true, (44119/250000)⟩⟩, ⟨.polynomial 38, [100, 105, 104, 17, 59, 42, 69], ⟨689, true, (3449/15625)⟩⟩, ⟨.polynomial 39, [58, 48, 1, 89, 59, 50, 97], ⟨468, false, (7489/31250)⟩⟩, ⟨.polynomial 39, [2, 90, 60, 51, 98, 93, 59], ⟨568, true, (24481/125000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (24481/125000)⟩, ⟨468, false, (7489/31250)⟩, ⟨689, true, (3449/15625)⟩, ⟨345, true, (44119/250000)⟩, ⟨178, true, (27707/200000)⟩, ⟨45, true, (179413/500000)⟩, ⟨358, true, (207049/1000000)⟩, ⟨146, true, (49229/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 121, [34, 45, 105, 38, 53, 57, 66], ⟨346, true, (26691/250000)⟩⟩, ⟨.polynomial 43, [12, 108, 104], ⟨29, true, (6559/15625)⟩⟩, ⟨.polynomial 99, [19, 114, 1], ⟨34, true, (97957/250000)⟩⟩, ⟨.polynomial 138, [49, 45, 61], ⟨36, true, (192651/1000000)⟩⟩, ⟨.polynomial 100, [50, 63, 42], ⟨38, true, (231887/1000000)⟩⟩, ⟨.polynomial 101, [51, 112, 31], ⟨39, true, (616861/1000000)⟩⟩, ⟨.polynomial 44, [14, 113, 31], ⟨49, true, (556933/1000000)⟩⟩, ⟨.polynomial 102, [117, 37, 100], ⟨15, true, (149913/500000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (149913/500000)⟩, ⟨49, true, (556933/1000000)⟩, ⟨39, true, (616861/1000000)⟩, ⟨38, true, (231887/1000000)⟩, ⟨36, true, (192651/1000000)⟩, ⟨34, true, (97957/250000)⟩, ⟨29, true, (6559/15625)⟩, ⟨346, true, (26691/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 103, [23, 116, 8], ⟨58, true, (281599/500000)⟩⟩, ⟨.polynomial 123, [119, 116, 33], ⟨59, true, (282513/1000000)⟩⟩, ⟨.polynomial 45, [23, 118, 101], ⟨18, true, (203567/500000)⟩⟩, ⟨.polynomial 46, [23, 119, 56], ⟨78, true, (204307/500000)⟩⟩, ⟨.polynomial 47, [24, 119, 34], ⟨69, true, (406149/1000000)⟩⟩, ⟨.polynomial 124, [1, 120, 41], ⟨89, true, (742037/1000000)⟩⟩, ⟨.polynomial 139, [119, 62, 21], ⟨124, true, (523361/1000000)⟩⟩, ⟨.polynomial 104, [120, 24, 69], ⟨249, true, (528789/1000000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (528789/1000000)⟩, ⟨124, true, (523361/1000000)⟩, ⟨89, true, (742037/1000000)⟩, ⟨69, true, (406149/1000000)⟩, ⟨78, true, (204307/500000)⟩, ⟨18, true, (203567/500000)⟩, ⟨59, true, (282513/1000000)⟩, ⟨58, true, (281599/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [35, 45, 109], ⟨125, true, (254293/500000)⟩⟩, ⟨.polynomial 51, [65, 37, 108], ⟨128, true, (231523/500000)⟩⟩, ⟨.polynomial 105, [85, 84, 22], ⟨128, false, (737863/1000000)⟩⟩, ⟨.polynomial 53, [39, 28, 21], ⟨289, true, (283729/500000)⟩⟩, ⟨.polynomial 126, [19, 78, 69], ⟨347, true, (182531/500000)⟩⟩, ⟨.polynomial 106, [68, 47, 86], ⟨349, false, (303027/500000)⟩⟩, ⟨.polynomial 55, [36, 92, 115], ⟨135, true, (141769/250000)⟩⟩, ⟨.polynomial 107, [75, 121, 25], ⟨389, true, (111493/250000)⟩⟩]
def state53 : List Endpoint := [⟨389, true, (111493/250000)⟩, ⟨135, true, (141769/250000)⟩, ⟨349, false, (303027/500000)⟩, ⟨347, true, (182531/500000)⟩, ⟨289, true, (283729/500000)⟩, ⟨128, false, (737863/1000000)⟩, ⟨128, true, (231523/500000)⟩, ⟨125, true, (254293/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨389, true, (111493/250000)⟩, ⟨135, true, (141769/250000)⟩, ⟨349, false, (303027/500000)⟩, ⟨347, true, (182531/500000)⟩, ⟨289, true, (283729/500000)⟩, ⟨128, false, (737863/1000000)⟩, ⟨128, true, (231523/500000)⟩, ⟨125, true, (254293/500000)⟩, ⟨249, true, (528789/1000000)⟩, ⟨124, true, (523361/1000000)⟩, ⟨89, true, (742037/1000000)⟩, ⟨69, true, (406149/1000000)⟩, ⟨78, true, (204307/500000)⟩, ⟨18, true, (203567/500000)⟩, ⟨59, true, (282513/1000000)⟩, ⟨58, true, (281599/500000)⟩, ⟨15, true, (149913/500000)⟩, ⟨49, true, (556933/1000000)⟩, ⟨39, true, (616861/1000000)⟩, ⟨38, true, (231887/1000000)⟩, ⟨36, true, (192651/1000000)⟩, ⟨34, true, (97957/250000)⟩, ⟨29, true, (6559/15625)⟩, ⟨346, true, (26691/250000)⟩, ⟨468, false, (7489/31250)⟩, ⟨689, true, (3449/15625)⟩, ⟨345, true, (44119/250000)⟩, ⟨178, true, (27707/200000)⟩, ⟨45, true, (179413/500000)⟩, ⟨146, true, (49229/250000)⟩, ⟨47, true, (66601/250000)⟩, ⟨269, true, (210121/1000000)⟩, ⟨79, false, (8449/50000)⟩, ⟨27, true, (14611/62500)⟩, ⟨67, true, (100267/500000)⟩, ⟨357, true, (1107/4000)⟩, ⟨136, true, (178333/1000000)⟩, ⟨457, true, (210737/1000000)⟩, ⟨257, true, (28621/125000)⟩, ⟨268, true, (136601/1000000)⟩, ⟨589, true, (138087/1000000)⟩, ⟨259, true, (123031/500000)⟩, ⟨489, true, (12503/100000)⟩, ⟨127, true, (93309/500000)⟩, ⟨17, true, (56913/500000)⟩, ⟨14, true, (315289/1000000)⟩, ⟨239, true, (216427/1000000)⟩, ⟨123, true, (142911/1000000)⟩, ⟨28, true, (48931/250000)⟩, ⟨247, true, (79263/200000)⟩, ⟨245, true, (181263/500000)⟩, ⟨24, true, (76481/200000)⟩, ⟨678, true, (2877/25000)⟩, ⟨347, false, (116589/250000)⟩, ⟨126, true, (46689/200000)⟩, ⟨146, false, (317869/1000000)⟩, ⟨236, true, (6607/62500)⟩, ⟨69, false, (527943/1000000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨37, false, (475213/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨138, false, (78309644551/125000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 45, 47, 51, 53, 54, 55, 56, 57, 59, 63, 64, 68, 69, 71, 72, 75, 77, 79, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [37, 87, 86], ⟨145, true, (396737/1000000)⟩⟩, ⟨.polynomial 140, [56, 25, 85], ⟨148, false, (464517/1000000)⟩⟩, ⟨.polynomial 61, [24, 59], ⟨26, true, (10157/50000)⟩⟩, ⟨.polynomial 66, [19], ⟨13, true, (149913/500000)⟩⟩, ⟨.polynomial 67, [3], ⟨134, false, (603263/1000000)⟩⟩, ⟨.polynomial 141, [31], ⟨135, false, (205881/250000)⟩⟩, ⟨.polynomial 141, [7], ⟨345, false, (108231/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [89, 102, 109, 4, 23, 14, 6], ⟨156, true, (367691/1000000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (367691/1000000)⟩, ⟨345, false, (108231/250000)⟩, ⟨135, false, (205881/250000)⟩, ⟨134, false, (603263/1000000)⟩, ⟨13, true, (149913/500000)⟩, ⟨26, true, (10157/50000)⟩, ⟨148, false, (464517/1000000)⟩, ⟨145, true, (396737/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [90, 103, 110, 5, 52, 51, 95], ⟨167, true, (6967/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [89, 102, 106, 42, 60, 86], ⟨47, false, (104963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [90, 103, 107, 43, 58, 85], ⟨78, false, (98309/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [91, 104, 108, 44, 31, 67, 101], ⟨367, true, (113947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [92, 105, 109, 45, 30, 58], ⟨379, true, (155347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [93, 106, 110, 46, 114, 76, 55], ⟨478, true, (76321/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [94, 107, 111, 47, 31, 22], ⟨479, true, (202407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [95, 108, 112, 48, 29, 56], ⟨579, true, (4927/50000)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (4927/50000)⟩, ⟨479, true, (202407/1000000)⟩, ⟨478, true, (76321/500000)⟩, ⟨379, true, (155347/1000000)⟩, ⟨367, true, (113947/1000000)⟩, ⟨78, false, (98309/200000)⟩, ⟨47, false, (104963/250000)⟩, ⟨167, true, (6967/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 1,8, true⟩, [96, 109, 113, 49, 29, 22, 82], ⟨178, false, (257181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [97, 110, 114, 50, 28, 48], ⟨679, true, (114889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [98, 111, 115, 51, 28, 22], ⟨789, true, (61031/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, true⟩, [8, 71, 117, 53, 81, 98], ⟨36, false, (353961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [9, 72, 118, 54, 52, 95], ⟨69, false, (258757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [10, 73, 119, 55, 122, 7], ⟨468, true, (47099/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [11, 74, 120, 56, 39, 7, 64], ⟨469, true, (120393/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [12, 75, 121, 57, 37, 7, 63], ⟨569, true, (31549/200000)⟩⟩]
def state56 : List Endpoint := [⟨569, true, (31549/200000)⟩, ⟨469, true, (120393/500000)⟩, ⟨468, true, (47099/500000)⟩, ⟨69, false, (258757/500000)⟩, ⟨36, false, (353961/1000000)⟩, ⟨789, true, (61031/250000)⟩, ⟨679, true, (114889/1000000)⟩, ⟨178, false, (257181/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [99, 49, 35, 122, 128, 120, 70], ⟨236, true, (106633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [100, 6, 122, 37, 129, 121, 71], ⟨237, true, (1529/10000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,8, true⟩, [101, 7, 123, 38, 105, 95], ⟨378, false, (249111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [101, 4, 58, 122, 123, 118, 27], ⟨368, true, (66883/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [33, 112, 67, 82, 78, 27, 117], ⟨456, true, (183201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [34, 113, 68, 83, 78, 116, 15], ⟨467, true, (150099/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [103, 113, 123, 73, 124, 22, 6], ⟨567, true, (20867/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [84, 1, 19, 54, 78, 40, 74], ⟨126, true, (122937/500000)⟩⟩]
def state57 : List Endpoint := [⟨126, true, (122937/500000)⟩, ⟨567, true, (20867/125000)⟩, ⟨467, true, (150099/1000000)⟩, ⟨456, true, (183201/1000000)⟩, ⟨368, true, (66883/500000)⟩, ⟨378, false, (249111/500000)⟩, ⟨237, true, (1529/10000)⟩, ⟨236, true, (106633/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [85, 2, 20, 55, 27, 119], ⟨146, false, (74117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [35, 10, 123, 56, 7, 82, 126], ⟨267, true, (81671/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [104, 118, 6, 70, 37, 121, 20], ⟨467, true, (30073/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [8, 87, 7, 23, 31, 79, 48], ⟨16, true, (22387/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [104, 122, 123, 73, 81, 52], ⟨17, true, (22831/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [105, 123, 124, 74, 46, 44], ⟨127, true, (191513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [106, 124, 125, 75, 31, 33], ⟨347, false, (91939/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [107, 125, 126, 76, 131, 40], ⟨137, true, (3091/15625)⟩⟩]
def state58 : List Endpoint := [⟨137, true, (3091/15625)⟩, ⟨347, false, (91939/200000)⟩, ⟨127, true, (191513/1000000)⟩, ⟨17, true, (22831/200000)⟩, ⟨16, true, (22387/100000)⟩, ⟨467, true, (30073/200000)⟩, ⟨267, true, (81671/500000)⟩, ⟨146, false, (74117/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨137, true, (3091/15625)⟩, ⟨347, false, (91939/200000)⟩, ⟨127, true, (191513/1000000)⟩, ⟨17, true, (22831/200000)⟩, ⟨16, true, (22387/100000)⟩, ⟨467, true, (30073/200000)⟩, ⟨267, true, (81671/500000)⟩, ⟨146, false, (74117/250000)⟩, ⟨126, true, (122937/500000)⟩, ⟨567, true, (20867/125000)⟩, ⟨456, true, (183201/1000000)⟩, ⟨368, true, (66883/500000)⟩, ⟨236, true, (106633/1000000)⟩, ⟨469, true, (120393/500000)⟩, ⟨468, true, (47099/500000)⟩, ⟨69, false, (258757/500000)⟩, ⟨36, false, (353961/1000000)⟩, ⟨789, true, (61031/250000)⟩, ⟨679, true, (114889/1000000)⟩, ⟨178, false, (257181/1000000)⟩, ⟨579, true, (4927/50000)⟩, ⟨479, true, (202407/1000000)⟩, ⟨478, true, (76321/500000)⟩, ⟨379, true, (155347/1000000)⟩, ⟨367, true, (113947/1000000)⟩, ⟨78, false, (98309/200000)⟩, ⟨47, false, (104963/250000)⟩, ⟨167, true, (6967/62500)⟩, ⟨135, false, (205881/250000)⟩, ⟨134, false, (603263/1000000)⟩, ⟨13, true, (149913/500000)⟩, ⟨26, true, (10157/50000)⟩, ⟨148, false, (464517/1000000)⟩, ⟨145, true, (396737/1000000)⟩, ⟨289, true, (283729/500000)⟩, ⟨89, true, (742037/1000000)⟩, ⟨69, true, (406149/1000000)⟩, ⟨18, true, (203567/500000)⟩, ⟨58, true, (281599/500000)⟩, ⟨39, true, (616861/1000000)⟩, ⟨38, true, (231887/1000000)⟩, ⟨34, true, (97957/250000)⟩, ⟨29, true, (6559/15625)⟩, ⟨346, true, (26691/250000)⟩, ⟨689, true, (3449/15625)⟩, ⟨178, true, (27707/200000)⟩, ⟨45, true, (179413/500000)⟩, ⟨146, true, (49229/250000)⟩, ⟨47, true, (66601/250000)⟩, ⟨269, true, (210121/1000000)⟩, ⟨357, true, (1107/4000)⟩, ⟨136, true, (178333/1000000)⟩, ⟨257, true, (28621/125000)⟩, ⟨268, true, (136601/1000000)⟩, ⟨589, true, (138087/1000000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨248, true, (60933/500000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨39, false, (9817289941/12500000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨28, false, (442917372009/1000000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 44, 50, 51, 53, 55, 58, 59, 61, 62, 63, 65, 67, 68, 69, 70, 71, 75, 76, 78, 79, 80, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [63, 78, 21, 82, 41, 30, 39], ⟨37, true, (376597/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 79, 22, 83, 98, 5, 37], ⟨67, true, (102617/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 80, 23, 84, 98, 39, 37], ⟨78, true, (52281/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 81, 24, 85, 17, 82, 47], ⟨678, true, (117199/1000000)⟩⟩, ⟨.polynomial 0, [35, 101, 94], ⟨24, true, (19457/50000)⟩⟩, ⟨.polynomial 2, [4, 97, 28], ⟨39, true, (39059/62500)⟩⟩, ⟨.polynomial 142, [103, 99, 20], ⟨48, true, (140099/500000)⟩⟩, ⟨.polynomial 69, [55, 99, 28], ⟨49, true, (561811/1000000)⟩⟩]
def state59 : List Endpoint := [⟨49, true, (561811/1000000)⟩, ⟨48, true, (140099/500000)⟩, ⟨39, true, (39059/62500)⟩, ⟨24, true, (19457/50000)⟩, ⟨678, true, (117199/1000000)⟩, ⟨78, true, (52281/125000)⟩, ⟨67, true, (102617/500000)⟩, ⟨37, true, (376597/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [103, 11, 89], ⟨15, true, (60031/200000)⟩⟩, ⟨.polynomial 127, [104, 101, 29], ⟨59, true, (14227/50000)⟩⟩, ⟨.polynomial 71, [14, 103, 89], ⟨18, true, (40987/100000)⟩⟩, ⟨.polynomial 128, [9, 103, 29], ⟨69, true, (413123/1000000)⟩⟩, ⟨.polynomial 129, [37, 105, 8], ⟨67, false, (140673/500000)⟩⟩, ⟨.polynomial 110, [10, 105, 30], ⟨89, true, (188843/250000)⟩⟩, ⟨.polynomial 110, [84, 11, 106], ⟨789, false, (41339/125000)⟩⟩, ⟨.polynomial 72, [105, 104, 25], ⟨245, true, (369201/1000000)⟩⟩]
def state60 : List Endpoint := [⟨245, true, (369201/1000000)⟩, ⟨789, false, (41339/125000)⟩, ⟨89, true, (188843/250000)⟩, ⟨67, false, (140673/500000)⟩, ⟨69, true, (413123/1000000)⟩, ⟨18, true, (40987/100000)⟩, ⟨59, true, (14227/50000)⟩, ⟨15, true, (60031/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 130, [106, 24, 63], ⟨124, true, (53579/100000)⟩⟩, ⟨.polynomial 73, [107, 66, 30], ⟨249, true, (543907/1000000)⟩⟩, ⟨.polynomial 74, [70, 20, 99], ⟨125, true, (513481/1000000)⟩⟩, ⟨.polynomial 75, [27, 72, 98], ⟨128, true, (19019/40000)⟩⟩, ⟨.polynomial 76, [22, 108, 98], ⟨129, true, (377513/1000000)⟩⟩, ⟨.polynomial 112, [27, 74, 17], ⟨278, true, (208571/500000)⟩⟩, ⟨.polynomial 77, [65, 46, 27], ⟨347, true, (92769/250000)⟩⟩, ⟨.polynomial 143, [73, 23, 104], ⟨135, true, (283787/500000)⟩⟩]
def state61 : List Endpoint := [⟨135, true, (283787/500000)⟩, ⟨347, true, (92769/250000)⟩, ⟨278, true, (208571/500000)⟩, ⟨129, true, (377513/1000000)⟩, ⟨128, true, (19019/40000)⟩, ⟨125, true, (513481/1000000)⟩, ⟨249, true, (543907/1000000)⟩, ⟨124, true, (53579/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 78, [75, 35, 103], ⟨138, true, (405099/1000000)⟩⟩, ⟨.polynomial 113, [25, 48, 103], ⟨139, true, (446171/1000000)⟩⟩, ⟨.polynomial 79, [50, 37, 22], ⟨378, true, (22807/62500)⟩⟩, ⟨.polynomial 80, [38, 112, 71], ⟨389, true, (223751/500000)⟩⟩, ⟨.polynomial 4, [110, 49, 106], ⟨149, true, (388407/1000000)⟩⟩, ⟨.polynomial 81, [110, 38, 56], ⟨156, true, (23213/62500)⟩⟩, ⟨.polynomial 114, [57, 108, 48], ⟨169, true, (319361/1000000)⟩⟩, ⟨.polynomial 82, [76, 109, 48], ⟨189, true, (475659/1000000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (475659/1000000)⟩, ⟨169, true, (319361/1000000)⟩, ⟨156, true, (23213/62500)⟩, ⟨149, true, (388407/1000000)⟩, ⟨389, true, (223751/500000)⟩, ⟨378, true, (22807/62500)⟩, ⟨139, true, (446171/1000000)⟩, ⟨138, true, (405099/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 6, [131, 18, 74, 72, 105], ⟨28, true, (106693/500000)⟩⟩, ⟨.polynomial 115, [132, 92, 28, 124, 109], ⟨234, true, (3353/31250)⟩⟩, ⟨.polynomial 84, [133, 9, 64, 125, 108], ⟨123, true, (72727/500000)⟩⟩, ⟨.polynomial 85, [134, 8, 34, 126, 109], ⟨237, true, (153003/1000000)⟩⟩, ⟨.polynomial 11, [135, 8, 30, 127, 110], ⟨239, true, (221289/1000000)⟩⟩, ⟨.polynomial 12, [124, 121, 123, 70, 69], ⟨345, true, (179309/1000000)⟩⟩, ⟨.polynomial 86, [68, 71, 29, 125, 66], ⟨14, true, (5098/15625)⟩⟩, ⟨.polynomial 87, [0, 120, 30, 121, 103], ⟨17, true, (23251/200000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (23251/200000)⟩, ⟨14, true, (5098/15625)⟩, ⟨345, true, (179309/1000000)⟩, ⟨239, true, (221289/1000000)⟩, ⟨237, true, (153003/1000000)⟩, ⟨123, true, (72727/500000)⟩, ⟨234, true, (3353/31250)⟩, ⟨28, true, (106693/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨17, true, (23251/200000)⟩, ⟨14, true, (5098/15625)⟩, ⟨345, true, (179309/1000000)⟩, ⟨239, true, (221289/1000000)⟩, ⟨237, true, (153003/1000000)⟩, ⟨123, true, (72727/500000)⟩, ⟨234, true, (3353/31250)⟩, ⟨28, true, (106693/500000)⟩, ⟨189, true, (475659/1000000)⟩, ⟨169, true, (319361/1000000)⟩, ⟨156, true, (23213/62500)⟩, ⟨149, true, (388407/1000000)⟩, ⟨378, true, (22807/62500)⟩, ⟨139, true, (446171/1000000)⟩, ⟨135, true, (283787/500000)⟩, ⟨347, true, (92769/250000)⟩, ⟨278, true, (208571/500000)⟩, ⟨129, true, (377513/1000000)⟩, ⟨128, true, (19019/40000)⟩, ⟨125, true, (513481/1000000)⟩, ⟨249, true, (543907/1000000)⟩, ⟨124, true, (53579/100000)⟩, ⟨245, true, (369201/1000000)⟩, ⟨789, false, (41339/125000)⟩, ⟨89, true, (188843/250000)⟩, ⟨67, false, (140673/500000)⟩, ⟨69, true, (413123/1000000)⟩, ⟨18, true, (40987/100000)⟩, ⟨59, true, (14227/50000)⟩, ⟨15, true, (60031/200000)⟩, ⟨49, true, (561811/1000000)⟩, ⟨48, true, (140099/500000)⟩, ⟨39, true, (39059/62500)⟩, ⟨24, true, (19457/50000)⟩, ⟨678, true, (117199/1000000)⟩, ⟨78, true, (52281/125000)⟩, ⟨37, true, (376597/1000000)⟩, ⟨347, false, (91939/200000)⟩, ⟨467, true, (30073/200000)⟩, ⟨267, true, (81671/500000)⟩, ⟨146, false, (74117/250000)⟩, ⟨126, true, (122937/500000)⟩, ⟨456, true, (183201/1000000)⟩, ⟨368, true, (66883/500000)⟩, ⟨236, true, (106633/1000000)⟩, ⟨469, true, (120393/500000)⟩, ⟨69, false, (258757/500000)⟩, ⟨36, false, (353961/1000000)⟩, ⟨178, false, (257181/1000000)⟩, ⟨478, true, (76321/500000)⟩, ⟨367, true, (113947/1000000)⟩, ⟨78, false, (98309/200000)⟩, ⟨47, false, (104963/250000)⟩, ⟨135, false, (205881/250000)⟩, ⟨134, false, (603263/1000000)⟩, ⟨13, true, (149913/500000)⟩, ⟨145, true, (396737/1000000)⟩, ⟨289, true, (283729/500000)⟩, ⟨58, true, (281599/500000)⟩, ⟨38, true, (231887/1000000)⟩, ⟨29, true, (6559/15625)⟩, ⟨45, true, (179413/500000)⟩, ⟨146, true, (49229/250000)⟩, ⟨269, true, (210121/1000000)⟩, ⟨357, true, (1107/4000)⟩, ⟨589, true, (138087/1000000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨389, false, (9577778417/15625000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 45, 46, 47, 48, 50, 51, 52, 53, 55, 56, 59, 62, 64, 65, 66, 68, 69, 70, 73, 74, 78, 80, 82, 86, 87, 89, 90, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 16, [21, 89, 19, 90, 74], ⟨127, true, (24341/125000)⟩⟩, ⟨.polynomial 17, [96, 90, 15, 91, 75], ⟨137, true, (197917/1000000)⟩⟩, ⟨.polynomial 116, [37, 98, 102, 18, 25], ⟨27, true, (234921/1000000)⟩⟩, ⟨.polynomial 116, [38, 99, 103, 19, 74], ⟨789, true, (248329/1000000)⟩⟩, ⟨.polynomial 116, [75, 27, 39, 100, 20], ⟨79, false, (38697/250000)⟩⟩, ⟨.polynomial 19, [36, 70, 29, 97, 86], ⟨489, true, (12939/100000)⟩⟩, ⟨.polynomial 144, [37, 40, 107, 55, 57], ⟨468, true, (95687/1000000)⟩⟩, ⟨.polynomial 117, [39, 103, 107, 10, 91], ⟨379, true, (493/3125)⟩⟩]
def state64 : List Endpoint := [⟨379, true, (493/3125)⟩, ⟨468, true, (95687/1000000)⟩, ⟨489, true, (12939/100000)⟩, ⟨79, false, (38697/250000)⟩, ⟨789, true, (248329/1000000)⟩, ⟨27, true, (234921/1000000)⟩, ⟨137, true, (197917/1000000)⟩, ⟨127, true, (24341/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 20, [68, 99, 36, 28, 90], ⟨259, true, (247469/1000000)⟩⟩, ⟨.polynomial 21, [39, 105, 109, 29, 93], ⟨479, true, (41227/200000)⟩⟩, ⟨.polynomial 118, [38, 106, 110, 1, 94], ⟨579, true, (4959/50000)⟩⟩, ⟨.polynomial 132, [71, 76, 39, 68, 91], ⟨259, true, (130309/500000)⟩⟩, ⟨.polynomial 133, [38, 108, 112, 75, 96], ⟨679, true, (116189/1000000)⟩⟩, ⟨.polynomial 119, [105, 113, 7, 116, 104, 48, 65], ⟨589, true, (28381/200000)⟩⟩, ⟨.polynomial 91, [63, 58, 26, 112, 108, 53, 51], ⟨268, true, (142277/1000000)⟩⟩, ⟨.polynomial 120, [73, 111, 1, 12, 43, 31, 95], ⟨257, true, (9711/40000)⟩⟩]
def state65 : List Endpoint := [⟨257, true, (9711/40000)⟩, ⟨268, true, (142277/1000000)⟩, ⟨589, true, (28381/200000)⟩, ⟨679, true, (116189/1000000)⟩, ⟨259, true, (130309/500000)⟩, ⟨579, true, (4959/50000)⟩, ⟨479, true, (41227/200000)⟩, ⟨259, true, (247469/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 25, [72, 112, 105, 36, 106, 4, 94], ⟨457, true, (21951/100000)⟩⟩, ⟨.polynomial 145, [97, 71, 48, 30, 11, 72, 47], ⟨138, false, (306253/500000)⟩⟩, ⟨.polynomial 26, [25, 111, 42, 62, 78, 61, 95], ⟨36, true, (199551/1000000)⟩⟩, ⟨.polynomial 92, [37, 112, 27, 63, 36, 62, 96], ⟨136, true, (92697/500000)⟩⟩, ⟨.polynomial 93, [53, 70, 118, 56, 124, 24, 57], ⟨26, true, (509/2500)⟩⟩, ⟨.polynomial 94, [82, 71, 63, 57, 125, 85, 58], ⟨56, true, (295017/1000000)⟩⟩, ⟨.polynomial 135, [80, 14, 8, 58, 50, 34, 102], ⟨357, true, (292321/1000000)⟩⟩, ⟨.polynomial 29, [110, 55, 124, 36, 50, 116, 98], ⟨16, true, (56173/250000)⟩⟩]
def state66 : List Endpoint := [⟨16, true, (56173/250000)⟩, ⟨357, true, (292321/1000000)⟩, ⟨56, true, (295017/1000000)⟩, ⟨26, true, (509/2500)⟩, ⟨136, true, (92697/500000)⟩, ⟨36, true, (199551/1000000)⟩, ⟨138, false, (306253/500000)⟩, ⟨457, true, (21951/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 31, [120, 25, 124, 45, 84, 114, 97], ⟨27, true, (240587/1000000)⟩⟩, ⟨.polynomial 146, [6, 115, 75, 26, 61, 87, 79], ⟨67, true, (107659/500000)⟩⟩, ⟨.polynomial 147, [77, 80, 38, 27, 85, 116, 62], ⟨148, false, (12937/31250)⟩⟩, ⟨.polynomial 148, [71, 117, 77, 48, 31, 89, 81], ⟨267, true, (5237/31250)⟩⟩, ⟨.polynomial 96, [72, 39, 121, 49, 31, 90, 82], ⟨269, true, (44697/200000)⟩⟩, ⟨.polynomial 35, [134, 119, 58, 44, 84, 12, 82], ⟨47, true, (278903/1000000)⟩⟩, ⟨.polynomial 36, [61, 39, 24, 6, 60, 117, 110], ⟨146, true, (101433/500000)⟩⟩, ⟨.polynomial 136, [33, 118, 123, 11, 125, 41, 71], ⟨358, true, (230913/1000000)⟩⟩]
def state67 : List Endpoint := [⟨358, true, (230913/1000000)⟩, ⟨146, true, (101433/500000)⟩, ⟨47, true, (278903/1000000)⟩, ⟨269, true, (44697/200000)⟩, ⟨267, true, (5237/31250)⟩, ⟨148, false, (12937/31250)⟩, ⟨67, true, (107659/500000)⟩, ⟨27, true, (240587/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨358, true, (230913/1000000)⟩, ⟨146, true, (101433/500000)⟩, ⟨47, true, (278903/1000000)⟩, ⟨269, true, (44697/200000)⟩, ⟨267, true, (5237/31250)⟩, ⟨148, false, (12937/31250)⟩, ⟨67, true, (107659/500000)⟩, ⟨27, true, (240587/1000000)⟩, ⟨16, true, (56173/250000)⟩, ⟨357, true, (292321/1000000)⟩, ⟨56, true, (295017/1000000)⟩, ⟨26, true, (509/2500)⟩, ⟨136, true, (92697/500000)⟩, ⟨36, true, (199551/1000000)⟩, ⟨138, false, (306253/500000)⟩, ⟨457, true, (21951/100000)⟩, ⟨257, true, (9711/40000)⟩, ⟨268, true, (142277/1000000)⟩, ⟨589, true, (28381/200000)⟩, ⟨679, true, (116189/1000000)⟩, ⟨259, true, (130309/500000)⟩, ⟨579, true, (4959/50000)⟩, ⟨479, true, (41227/200000)⟩, ⟨379, true, (493/3125)⟩, ⟨468, true, (95687/1000000)⟩, ⟨489, true, (12939/100000)⟩, ⟨79, false, (38697/250000)⟩, ⟨789, true, (248329/1000000)⟩, ⟨137, true, (197917/1000000)⟩, ⟨127, true, (24341/125000)⟩, ⟨17, true, (23251/200000)⟩, ⟨14, true, (5098/15625)⟩, ⟨239, true, (221289/1000000)⟩, ⟨123, true, (72727/500000)⟩, ⟨234, true, (3353/31250)⟩, ⟨28, true, (106693/500000)⟩, ⟨378, true, (22807/62500)⟩, ⟨135, true, (283787/500000)⟩, ⟨245, true, (369201/1000000)⟩, ⟨89, true, (188843/250000)⟩, ⟨67, false, (140673/500000)⟩, ⟨48, true, (140099/500000)⟩, ⟨678, true, (117199/1000000)⟩, ⟨37, true, (376597/1000000)⟩, ⟨347, false, (91939/200000)⟩, ⟨467, true, (30073/200000)⟩, ⟨126, true, (122937/500000)⟩, ⟨368, true, (66883/500000)⟩, ⟨236, true, (106633/1000000)⟩, ⟨469, true, (120393/500000)⟩, ⟨69, false, (258757/500000)⟩, ⟨36, false, (353961/1000000)⟩, ⟨178, false, (257181/1000000)⟩, ⟨478, true, (76321/500000)⟩, ⟨367, true, (113947/1000000)⟩, ⟨78, false, (98309/200000)⟩, ⟨134, false, (603263/1000000)⟩, ⟨145, true, (396737/1000000)⟩, ⟨29, true, (6559/15625)⟩, ⟨578, false, (475677/1000000)⟩, ⟨479, false, (147163/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 37, 38, 39, 44, 46, 54, 56, 57, 63, 66, 68, 69, 70, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 88, 92, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 37, [41, 78, 25, 30, 39, 82, 74], ⟨178, true, (17773/125000)⟩⟩, ⟨.polynomial 137, [85, 29, 1, 83, 87, 82, 53], ⟨345, true, (1887/10000)⟩⟩, ⟨.polynomial 38, [90, 95, 94, 19, 60, 44, 66], ⟨689, true, (227191/1000000)⟩⟩, ⟨.polynomial 39, [1, 82, 60, 50, 40, 27, 59], ⟨568, true, (207087/1000000)⟩⟩, ⟨.polynomial 121, [38, 46, 94, 40, 52, 57, 65], ⟨346, true, (109281/1000000)⟩⟩, ⟨.polynomial 42, [16, 101, 95], ⟨24, true, (487/1250)⟩⟩, ⟨.polynomial 43, [13, 98, 94], ⟨29, true, (426587/1000000)⟩⟩, ⟨.polynomial 99, [20, 103, 2], ⟨34, true, (50229/125000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (50229/125000)⟩, ⟨29, true, (426587/1000000)⟩, ⟨24, true, (487/1250)⟩, ⟨346, true, (109281/1000000)⟩, ⟨568, true, (207087/1000000)⟩, ⟨689, true, (227191/1000000)⟩, ⟨345, true, (1887/10000)⟩, ⟨178, true, (17773/125000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 138, [51, 48, 62], ⟨36, true, (104599/500000)⟩⟩, ⟨.polynomial 149, [60, 59, 94], ⟨39, false, (31139/40000)⟩⟩, ⟨.polynomial 100, [53, 65, 46], ⟨38, true, (62491/250000)⟩⟩, ⟨.polynomial 101, [54, 103, 34], ⟨39, true, (627357/1000000)⟩⟩, ⟨.polynomial 150, [108, 105, 36], ⟨48, true, (281687/1000000)⟩⟩, ⟨.polynomial 44, [15, 105, 35], ⟨49, true, (289019/500000)⟩⟩, ⟨.polynomial 102, [109, 44, 95], ⟨15, true, (60451/200000)⟩⟩, ⟨.polynomial 103, [25, 108, 11], ⟨58, true, (18597/31250)⟩⟩]
def state69 : List Endpoint := [⟨58, true, (18597/31250)⟩, ⟨15, true, (60451/200000)⟩, ⟨49, true, (289019/500000)⟩, ⟨48, true, (281687/1000000)⟩, ⟨39, true, (627357/1000000)⟩, ⟨38, true, (62491/250000)⟩, ⟨39, false, (31139/40000)⟩, ⟨36, true, (104599/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 123, [111, 108, 37], ⟨59, true, (14259/50000)⟩⟩, ⟨.polynomial 45, [25, 110, 96], ⟨18, true, (102673/250000)⟩⟩, ⟨.polynomial 46, [24, 111, 60], ⟨78, true, (425517/1000000)⟩⟩, ⟨.polynomial 47, [25, 111, 38], ⟨69, true, (424507/1000000)⟩⟩, ⟨.polynomial 124, [1, 112, 47], ⟨89, true, (383423/500000)⟩⟩, ⟨.polynomial 139, [111, 67, 22], ⟨124, true, (27087/50000)⟩⟩, ⟨.polynomial 151, [112, 26, 67], ⟨247, true, (410949/1000000)⟩⟩, ⟨.polynomial 104, [113, 26, 72], ⟨249, true, (557271/1000000)⟩⟩]
def state70 : List Endpoint := [⟨249, true, (557271/1000000)⟩, ⟨247, true, (410949/1000000)⟩, ⟨124, true, (27087/50000)⟩, ⟨89, true, (383423/500000)⟩, ⟨69, true, (424507/1000000)⟩, ⟨78, true, (425517/1000000)⟩, ⟨18, true, (102673/250000)⟩, ⟨59, true, (14259/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [40, 53, 105], ⟨125, true, (530503/1000000)⟩⟩, ⟨.polynomial 152, [114, 42, 21], ⟨258, true, (110591/250000)⟩⟩, ⟨.polynomial 51, [72, 43, 105], ⟨128, true, (481151/1000000)⟩⟩, ⟨.polynomial 105, [89, 88, 26], ⟨128, false, (367107/500000)⟩⟩, ⟨.polynomial 53, [45, 31, 25], ⟨289, true, (592953/1000000)⟩⟩, ⟨.polynomial 126, [24, 83, 74], ⟨347, true, (373593/1000000)⟩⟩, ⟨.polynomial 106, [74, 53, 90], ⟨349, false, (596261/1000000)⟩⟩, ⟨.polynomial 55, [40, 59, 112], ⟨135, true, (291619/500000)⟩⟩]
def state71 : List Endpoint := [⟨135, true, (291619/500000)⟩, ⟨349, false, (596261/1000000)⟩, ⟨347, true, (373593/1000000)⟩, ⟨289, true, (592953/1000000)⟩, ⟨128, false, (367107/500000)⟩, ⟨128, true, (481151/1000000)⟩, ⟨258, true, (110591/250000)⟩, ⟨125, true, (530503/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨135, true, (291619/500000)⟩, ⟨349, false, (596261/1000000)⟩, ⟨347, true, (373593/1000000)⟩, ⟨289, true, (592953/1000000)⟩, ⟨128, false, (367107/500000)⟩, ⟨128, true, (481151/1000000)⟩, ⟨258, true, (110591/250000)⟩, ⟨125, true, (530503/1000000)⟩, ⟨249, true, (557271/1000000)⟩, ⟨247, true, (410949/1000000)⟩, ⟨124, true, (27087/50000)⟩, ⟨89, true, (383423/500000)⟩, ⟨69, true, (424507/1000000)⟩, ⟨78, true, (425517/1000000)⟩, ⟨18, true, (102673/250000)⟩, ⟨59, true, (14259/50000)⟩, ⟨58, true, (18597/31250)⟩, ⟨15, true, (60451/200000)⟩, ⟨49, true, (289019/500000)⟩, ⟨48, true, (281687/1000000)⟩, ⟨39, true, (627357/1000000)⟩, ⟨38, true, (62491/250000)⟩, ⟨39, false, (31139/40000)⟩, ⟨36, true, (104599/500000)⟩, ⟨34, true, (50229/125000)⟩, ⟨29, true, (426587/1000000)⟩, ⟨24, true, (487/1250)⟩, ⟨346, true, (109281/1000000)⟩, ⟨689, true, (227191/1000000)⟩, ⟨345, true, (1887/10000)⟩, ⟨178, true, (17773/125000)⟩, ⟨146, true, (101433/500000)⟩, ⟨47, true, (278903/1000000)⟩, ⟨269, true, (44697/200000)⟩, ⟨148, false, (12937/31250)⟩, ⟨67, true, (107659/500000)⟩, ⟨27, true, (240587/1000000)⟩, ⟨136, true, (92697/500000)⟩, ⟨138, false, (306253/500000)⟩, ⟨457, true, (21951/100000)⟩, ⟨257, true, (9711/40000)⟩, ⟨268, true, (142277/1000000)⟩, ⟨589, true, (28381/200000)⟩, ⟨259, true, (130309/500000)⟩, ⟨489, true, (12939/100000)⟩, ⟨79, false, (38697/250000)⟩, ⟨127, true, (24341/125000)⟩, ⟨17, true, (23251/200000)⟩, ⟨14, true, (5098/15625)⟩, ⟨239, true, (221289/1000000)⟩, ⟨123, true, (72727/500000)⟩, ⟨28, true, (106693/500000)⟩, ⟨245, true, (369201/1000000)⟩, ⟨678, true, (117199/1000000)⟩, ⟨347, false, (91939/200000)⟩, ⟨126, true, (122937/500000)⟩, ⟨368, true, (66883/500000)⟩, ⟨236, true, (106633/1000000)⟩, ⟨69, false, (258757/500000)⟩, ⟨578, false, (475677/1000000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨189, false, (83593980087/125000000000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨249, false, (80522603429/100000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨49, false, (195784541961/250000000000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨24, false, (576156235871/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 44, 46, 47, 48, 49, 50, 52, 57, 58, 61, 62, 63, 64, 65, 67, 70, 74, 76, 78, 79, 80, 82, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 107, [56, 84, 28], ⟨389, true, (453957/1000000)⟩⟩, ⟨.polynomial 58, [40, 82, 81], ⟨145, true, (40551/100000)⟩⟩, ⟨.polynomial 60, [21, 78], ⟨248, true, (769/6250)⟩⟩, ⟨.polynomial 61, [28, 61], ⟨26, true, (42157/200000)⟩⟩, ⟨.polynomial 66, [21], ⟨13, true, (60451/200000)⟩⟩, ⟨.polynomial 67, [3], ⟨134, false, (59449/100000)⟩⟩, ⟨.polynomial 141, [35], ⟨135, false, (8113/10000)⟩⟩, ⟨.polynomial 141, [7], ⟨345, false, (208381/500000)⟩⟩]
def state72 : List Endpoint := [⟨345, false, (208381/500000)⟩, ⟨135, false, (8113/10000)⟩, ⟨134, false, (59449/100000)⟩, ⟨13, true, (60451/200000)⟩, ⟨26, true, (42157/200000)⟩, ⟨248, true, (769/6250)⟩, ⟨145, true, (40551/100000)⟩, ⟨389, true, (453957/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [84, 97, 103, 4, 25, 15, 6], ⟨156, true, (376873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [85, 98, 104, 5, 56, 55, 90], ⟨167, true, (56587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [85, 97, 101, 46, 107, 32], ⟨37, false, (470881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [86, 98, 102, 47, 37, 84], ⟨47, false, (418511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [87, 99, 103, 48, 63, 83], ⟨78, false, (122063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [88, 100, 104, 49, 36, 70, 97], ⟨367, true, (117203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [89, 101, 105, 50, 34, 63], ⟨379, true, (15821/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [90, 102, 106, 51, 34, 12, 59], ⟨478, true, (77839/500000)⟩⟩]
def state73 : List Endpoint := [⟨478, true, (77839/500000)⟩, ⟨379, true, (15821/100000)⟩, ⟨367, true, (117203/1000000)⟩, ⟨78, false, (122063/250000)⟩, ⟨47, false, (418511/1000000)⟩, ⟨37, false, (470881/1000000)⟩, ⟨167, true, (56587/500000)⟩, ⟨156, true, (376873/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [91, 103, 107, 52, 34, 24], ⟨479, true, (211651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [92, 104, 108, 53, 33, 23, 59], ⟨578, true, (282407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [93, 105, 109, 54, 33, 61], ⟨579, true, (101751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 1,8, true⟩, [94, 106, 110, 55, 33, 24, 83], ⟨178, false, (126571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [95, 107, 111, 56, 32, 53], ⟨679, true, (120803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [96, 108, 112, 57, 32, 24], ⟨789, true, (126751/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, true⟩, [9, 75, 114, 57, 11, 96], ⟨36, false, (348957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [10, 76, 115, 58, 117, 95], ⟨56, false, (461771/1000000)⟩⟩]
def state74 : List Endpoint := [⟨56, false, (461771/1000000)⟩, ⟨36, false, (348957/1000000)⟩, ⟨789, true, (126751/500000)⟩, ⟨679, true, (120803/1000000)⟩, ⟨178, false, (126571/500000)⟩, ⟨579, true, (101751/1000000)⟩, ⟨578, true, (282407/1000000)⟩, ⟨479, true, (211651/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [11, 77, 116, 59, 69, 95], ⟨69, false, (508969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [12, 78, 117, 60, 44, 9], ⟨468, true, (24317/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [13, 79, 118, 61, 44, 9, 70], ⟨469, true, (252751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [14, 80, 119, 62, 42, 8, 69], ⟨569, true, (5109/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [15, 81, 120, 63, 39, 6], ⟨689, true, (116179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [100, 0, 41, 121, 126, 119, 78], ⟨236, true, (10717/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [101, 8, 121, 43, 127, 120, 79], ⟨237, true, (31567/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [101, 4, 64, 120, 121, 116, 30], ⟨368, true, (4209/31250)⟩⟩]
def state75 : List Endpoint := [⟨368, true, (4209/31250)⟩, ⟨237, true, (31567/200000)⟩, ⟨236, true, (10717/100000)⟩, ⟨689, true, (116179/500000)⟩, ⟨569, true, (5109/31250)⟩, ⟨469, true, (252751/1000000)⟩, ⟨468, true, (24317/250000)⟩, ⟨69, false, (508969/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [36, 110, 73, 87, 84, 30, 115], ⟨456, true, (188543/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [37, 111, 74, 88, 42, 114, 17], ⟨467, true, (77131/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [103, 111, 121, 80, 122, 25, 6], ⟨567, true, (171843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [89, 1, 21, 62, 30, 83, 82], ⟨16, true, (232217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [90, 2, 22, 63, 86, 46, 82], ⟨126, true, (64551/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [91, 3, 23, 64, 31, 118], ⟨146, false, (279487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [92, 4, 24, 65, 105, 121, 97], ⟨568, false, (317243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [40, 12, 123, 66, 8, 48, 126], ⟨267, true, (85037/500000)⟩⟩]
def state76 : List Endpoint := [⟨267, true, (85037/500000)⟩, ⟨568, false, (317243/1000000)⟩, ⟨146, false, (279487/1000000)⟩, ⟨126, true, (64551/250000)⟩, ⟨16, true, (232217/1000000)⟩, ⟨567, true, (171843/1000000)⟩, ⟨467, true, (77131/500000)⟩, ⟨456, true, (188543/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨267, true, (85037/500000)⟩, ⟨568, false, (317243/1000000)⟩, ⟨146, false, (279487/1000000)⟩, ⟨126, true, (64551/250000)⟩, ⟨16, true, (232217/1000000)⟩, ⟨567, true, (171843/1000000)⟩, ⟨456, true, (188543/1000000)⟩, ⟨368, true, (4209/31250)⟩, ⟨237, true, (31567/200000)⟩, ⟨236, true, (10717/100000)⟩, ⟨689, true, (116179/500000)⟩, ⟨469, true, (252751/1000000)⟩, ⟨468, true, (24317/250000)⟩, ⟨69, false, (508969/1000000)⟩, ⟨56, false, (461771/1000000)⟩, ⟨36, false, (348957/1000000)⟩, ⟨789, true, (126751/500000)⟩, ⟨679, true, (120803/1000000)⟩, ⟨178, false, (126571/500000)⟩, ⟨579, true, (101751/1000000)⟩, ⟨578, true, (282407/1000000)⟩, ⟨479, true, (211651/1000000)⟩, ⟨478, true, (77839/500000)⟩, ⟨379, true, (15821/100000)⟩, ⟨367, true, (117203/1000000)⟩, ⟨78, false, (122063/250000)⟩, ⟨47, false, (418511/1000000)⟩, ⟨167, true, (56587/500000)⟩, ⟨345, false, (208381/500000)⟩, ⟨135, false, (8113/10000)⟩, ⟨134, false, (59449/100000)⟩, ⟨13, true, (60451/200000)⟩, ⟨26, true, (42157/200000)⟩, ⟨145, true, (40551/100000)⟩, ⟨135, true, (291619/500000)⟩, ⟨347, true, (373593/1000000)⟩, ⟨125, true, (530503/1000000)⟩, ⟨124, true, (27087/50000)⟩, ⟨58, true, (18597/31250)⟩, ⟨15, true, (60451/200000)⟩, ⟨39, true, (627357/1000000)⟩, ⟨38, true, (62491/250000)⟩, ⟨39, false, (31139/40000)⟩, ⟨36, true, (104599/500000)⟩, ⟨34, true, (50229/125000)⟩, ⟨29, true, (426587/1000000)⟩, ⟨346, true, (109281/1000000)⟩, ⟨178, true, (17773/125000)⟩, ⟨146, true, (101433/500000)⟩, ⟨47, true, (278903/1000000)⟩, ⟨269, true, (44697/200000)⟩, ⟨148, false, (12937/31250)⟩, ⟨67, true, (107659/500000)⟩, ⟨136, true, (92697/500000)⟩, ⟨138, false, (306253/500000)⟩, ⟨457, true, (21951/100000)⟩, ⟨257, true, (9711/40000)⟩, ⟨268, true, (142277/1000000)⟩, ⟨589, true, (28381/200000)⟩, ⟨14, true, (5098/15625)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨38, false, (450710416353/1000000000000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 40, 42, 47, 50, 56, 57, 60, 61, 62, 63, 64, 65, 67, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 88, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [54, 74, 7, 53, 35, 77, 22], ⟨467, true, (6183/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [66, 77, 78, 56, 60, 40], ⟨17, true, (29161/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [67, 78, 79, 57, 39, 38], ⟨127, true, (198991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 79, 80, 58, 31, 33], ⟨347, false, (451179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [69, 80, 81, 59, 86, 38], ⟨137, true, (25103/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [69, 78, 26, 82, 49, 36, 45], ⟨37, true, (190981/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 79, 27, 83, 18, 80, 16], ⟨678, true, (119957/1000000)⟩⟩, ⟨.polynomial 0, [39, 98, 92], ⟨24, true, (79357/200000)⟩⟩]
def state77 : List Endpoint := [⟨24, true, (79357/200000)⟩, ⟨678, true, (119957/1000000)⟩, ⟨37, true, (190981/500000)⟩, ⟨137, true, (25103/125000)⟩, ⟨347, false, (451179/1000000)⟩, ⟨127, true, (198991/1000000)⟩, ⟨17, true, (29161/250000)⟩, ⟨467, true, (6183/40000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 153, [51, 99, 54], ⟨34, true, (411479/1000000)⟩⟩, ⟨.polynomial 2, [3, 96, 32], ⟨39, true, (158293/250000)⟩⟩, ⟨.polynomial 142, [101, 98, 22], ⟨48, true, (70817/250000)⟩⟩, ⟨.polynomial 69, [60, 98, 32], ⟨49, true, (291777/500000)⟩⟩, ⟨.polynomial 70, [102, 10, 88], ⟨15, true, (75661/250000)⟩⟩, ⟨.polynomial 127, [103, 100, 32], ⟨59, true, (287751/1000000)⟩⟩, ⟨.polynomial 71, [18, 102, 88], ⟨18, true, (418217/1000000)⟩⟩, ⟨.polynomial 128, [67, 102, 32], ⟨69, true, (429121/1000000)⟩⟩]
def state78 : List Endpoint := [⟨69, true, (429121/1000000)⟩, ⟨18, true, (418217/1000000)⟩, ⟨59, true, (287751/1000000)⟩, ⟨15, true, (75661/250000)⟩, ⟨49, true, (291777/500000)⟩, ⟨48, true, (70817/250000)⟩, ⟨39, true, (158293/250000)⟩, ⟨34, true, (411479/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 129, [68, 104, 9], ⟨78, true, (17131/40000)⟩⟩, ⟨.polynomial 129, [42, 105, 10], ⟨67, false, (55059/200000)⟩⟩, ⟨.polynomial 110, [1, 105, 34], ⟨89, true, (774777/1000000)⟩⟩, ⟨.polynomial 110, [88, 2, 106], ⟨789, false, (64137/200000)⟩⟩, ⟨.polynomial 72, [105, 104, 26], ⟨245, true, (374543/1000000)⟩⟩, ⟨.polynomial 130, [106, 24, 69], ⟨124, true, (55407/100000)⟩⟩, ⟨.polynomial 73, [107, 72, 33], ⟨249, true, (142309/250000)⟩⟩, ⟨.polynomial 74, [79, 20, 99], ⟨125, true, (267383/500000)⟩⟩]
def state79 : List Endpoint := [⟨125, true, (267383/500000)⟩, ⟨249, true, (142309/250000)⟩, ⟨124, true, (55407/100000)⟩, ⟨245, true, (374543/1000000)⟩, ⟨789, false, (64137/200000)⟩, ⟨89, true, (774777/1000000)⟩, ⟨67, false, (55059/200000)⟩, ⟨78, true, (17131/40000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 112, [24, 81, 17], ⟨278, true, (108077/250000)⟩⟩, ⟨.polynomial 131, [82, 75, 35], ⟨289, true, (14953/25000)⟩⟩, ⟨.polynomial 77, [72, 50, 25], ⟨347, true, (381059/1000000)⟩⟩, ⟨.polynomial 113, [22, 50, 100], ⟨139, true, (226017/500000)⟩⟩, ⟨.polynomial 79, [52, 35, 21], ⟨378, true, (46481/125000)⟩⟩, ⟨.polynomial 80, [36, 109, 39], ⟨389, true, (230023/500000)⟩⟩, ⟨.polynomial 4, [107, 51, 103], ⟨149, true, (397651/1000000)⟩⟩, ⟨.polynomial 81, [107, 36, 58], ⟨156, true, (378017/1000000)⟩⟩]
def state80 : List Endpoint := [⟨156, true, (378017/1000000)⟩, ⟨149, true, (397651/1000000)⟩, ⟨389, true, (230023/500000)⟩, ⟨378, true, (46481/125000)⟩, ⟨139, true, (226017/500000)⟩, ⟨347, true, (381059/1000000)⟩, ⟨289, true, (14953/25000)⟩, ⟨278, true, (108077/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 154, [108, 52, 79], ⟨158, true, (517591/1000000)⟩⟩, ⟨.polynomial 114, [60, 106, 50], ⟨169, true, (326977/1000000)⟩⟩, ⟨.polynomial 6, [127, 15, 79, 75, 76], ⟨28, true, (57383/250000)⟩⟩, ⟨.polynomial 155, [0, 21, 80, 73, 104], ⟨25, true, (9499/25000)⟩⟩, ⟨.polynomial 11, [129, 6, 26, 122, 107], ⟨239, true, (9023/40000)⟩⟩, ⟨.polynomial 12, [119, 116, 118, 70, 88], ⟨345, true, (6349/31250)⟩⟩, ⟨.polynomial 86, [69, 71, 25, 120, 67], ⟨14, true, (13487/40000)⟩⟩, ⟨.polynomial 87, [0, 115, 26, 116, 104], ⟨17, true, (5937/50000)⟩⟩]
def state81 : List Endpoint := [⟨17, true, (5937/50000)⟩, ⟨14, true, (13487/40000)⟩, ⟨345, true, (6349/31250)⟩, ⟨239, true, (9023/40000)⟩, ⟨25, true, (9499/25000)⟩, ⟨28, true, (57383/250000)⟩, ⟨169, true, (326977/1000000)⟩, ⟨158, true, (517591/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨17, true, (5937/50000)⟩, ⟨14, true, (13487/40000)⟩, ⟨345, true, (6349/31250)⟩, ⟨239, true, (9023/40000)⟩, ⟨25, true, (9499/25000)⟩, ⟨28, true, (57383/250000)⟩, ⟨169, true, (326977/1000000)⟩, ⟨158, true, (517591/1000000)⟩, ⟨156, true, (378017/1000000)⟩, ⟨149, true, (397651/1000000)⟩, ⟨378, true, (46481/125000)⟩, ⟨139, true, (226017/500000)⟩, ⟨347, true, (381059/1000000)⟩, ⟨289, true, (14953/25000)⟩, ⟨278, true, (108077/250000)⟩, ⟨125, true, (267383/500000)⟩, ⟨249, true, (142309/250000)⟩, ⟨124, true, (55407/100000)⟩, ⟨245, true, (374543/1000000)⟩, ⟨789, false, (64137/200000)⟩, ⟨89, true, (774777/1000000)⟩, ⟨67, false, (55059/200000)⟩, ⟨78, true, (17131/40000)⟩, ⟨69, true, (429121/1000000)⟩, ⟨18, true, (418217/1000000)⟩, ⟨59, true, (287751/1000000)⟩, ⟨15, true, (75661/250000)⟩, ⟨49, true, (291777/500000)⟩, ⟨48, true, (70817/250000)⟩, ⟨39, true, (158293/250000)⟩, ⟨34, true, (411479/1000000)⟩, ⟨24, true, (79357/200000)⟩, ⟨678, true, (119957/1000000)⟩, ⟨37, true, (190981/500000)⟩, ⟨347, false, (451179/1000000)⟩, ⟨267, true, (85037/500000)⟩, ⟨568, false, (317243/1000000)⟩, ⟨146, false, (279487/1000000)⟩, ⟨126, true, (64551/250000)⟩, ⟨16, true, (232217/1000000)⟩, ⟨456, true, (188543/1000000)⟩, ⟨237, true, (31567/200000)⟩, ⟨236, true, (10717/100000)⟩, ⟨469, true, (252751/1000000)⟩, ⟨69, false, (508969/1000000)⟩, ⟨56, false, (461771/1000000)⟩, ⟨36, false, (348957/1000000)⟩, ⟨178, false, (126571/500000)⟩, ⟨478, true, (77839/500000)⟩, ⟨367, true, (117203/1000000)⟩, ⟨78, false, (122063/250000)⟩, ⟨47, false, (418511/1000000)⟩, ⟨167, true, (56587/500000)⟩, ⟨135, false, (8113/10000)⟩, ⟨134, false, (59449/100000)⟩, ⟨13, true, (60451/200000)⟩, ⟨26, true, (42157/200000)⟩, ⟨145, true, (40551/100000)⟩, ⟨38, true, (62491/250000)⟩, ⟨36, true, (104599/500000)⟩, ⟨29, true, (426587/1000000)⟩, ⟨146, true, (101433/500000)⟩, ⟨269, true, (44697/200000)⟩, ⟨589, true, (28381/200000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨145, false, (250559753743/500000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249440246257/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (70549/125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 42, 43, 44, 46, 48, 49, 51, 53, 54, 55, 58, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 81, 83, 85, 88, 90, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 16, [17, 78, 15, 79, 69], ⟨127, true, (202071/1000000)⟩⟩, ⟨.polynomial 156, [57, 33, 91, 36, 22], ⟨268, true, (149301/1000000)⟩⟩, ⟨.polynomial 157, [39, 38, 42, 78, 10], ⟨468, false, (188169/1000000)⟩⟩, ⟨.polynomial 88, [36, 88, 92, 44, 70], ⟨379, true, (8023/50000)⟩⟩, ⟨.polynomial 158, [4, 89, 93, 3, 71], ⟨179, true, (23841/250000)⟩⟩, ⟨.polynomial 116, [27, 90, 94, 19, 24], ⟨27, true, (62393/250000)⟩⟩, ⟨.polynomial 116, [28, 91, 95, 20, 73], ⟨789, true, (127909/500000)⟩⟩, ⟨.polynomial 159, [40, 59, 7, 56, 28], ⟨137, true, (25947/125000)⟩⟩]
def state82 : List Endpoint := [⟨137, true, (25947/125000)⟩, ⟨789, true, (127909/500000)⟩, ⟨27, true, (62393/250000)⟩, ⟨179, true, (23841/250000)⟩, ⟨379, true, (8023/50000)⟩, ⟨468, false, (188169/1000000)⟩, ⟨268, true, (149301/1000000)⟩, ⟨127, true, (202071/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 144, [36, 40, 98, 56, 58], ⟨468, true, (99247/1000000)⟩⟩, ⟨.polynomial 160, [99, 2, 29, 41, 59], ⟨689, true, (239079/1000000)⟩⟩, ⟨.polynomial 21, [37, 95, 99, 26, 85], ⟨479, true, (21491/100000)⟩⟩, ⟨.polynomial 132, [71, 74, 36, 24, 84], ⟨259, true, (34539/125000)⟩⟩, ⟨.polynomial 133, [35, 97, 101, 74, 87], ⟨679, true, (121663/1000000)⟩⟩, ⟨.polynomial 161, [102, 26, 33, 98, 88], ⟨789, true, (31993/125000)⟩⟩, ⟨.polynomial 162, [39, 0, 103, 77, 87], ⟨579, true, (51573/500000)⟩⟩, ⟨.polynomial 163, [72, 105, 22, 108, 96, 54, 60], ⟨148, true, (232679/1000000)⟩⟩]
def state83 : List Endpoint := [⟨148, true, (232679/1000000)⟩, ⟨579, true, (51573/500000)⟩, ⟨789, true, (31993/125000)⟩, ⟨679, true, (121663/1000000)⟩, ⟨259, true, (34539/125000)⟩, ⟨479, true, (21491/100000)⟩, ⟨689, true, (239079/1000000)⟩, ⟨468, true, (99247/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 164, [97, 39, 79, 109, 96, 106, 61], ⟨489, true, (133733/1000000)⟩⟩, ⟨.polynomial 119, [98, 106, 0, 109, 97, 39, 68], ⟨589, true, (145553/1000000)⟩⟩, ⟨.polynomial 165, [72, 68, 97, 76, 10, 46, 30], ⟨18, false, (546411/1000000)⟩⟩, ⟨.polynomial 166, [71, 77, 68, 43, 11, 109, 69], ⟨136, true, (197869/1000000)⟩⟩, ⟨.polynomial 25, [77, 105, 98, 36, 99, 8, 92], ⟨457, true, (22861/100000)⟩⟩, ⟨.polynomial 145, [94, 75, 49, 32, 4, 76, 48], ⟨138, false, (284523/500000)⟩⟩, ⟨.polynomial 167, [95, 56, 50, 18, 5, 55, 32], ⟨49, false, (38099/50000)⟩⟩, ⟨.polynomial 95, [55, 52, 45, 105, 113, 19, 44], ⟨389, true, (14837/31250)⟩⟩]
def state84 : List Endpoint := [⟨389, true, (14837/31250)⟩, ⟨49, false, (38099/50000)⟩, ⟨138, false, (284523/500000)⟩, ⟨457, true, (22861/100000)⟩, ⟨136, true, (197869/1000000)⟩, ⟨18, false, (546411/1000000)⟩, ⟨589, true, (145553/1000000)⟩, ⟨489, true, (133733/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 146, [83, 103, 73, 25, 57, 85, 78], ⟨67, true, (114771/500000)⟩⟩, ⟨.polynomial 146, [46, 79, 84, 104, 74, 26, 58], ⟨146, false, (274077/1000000)⟩⟩, ⟨.polynomial 147, [76, 80, 59, 10, 84, 105, 36], ⟨14, false, (479067/1000000)⟩⟩, ⟨.polynomial 148, [69, 106, 76, 44, 68, 88, 81], ⟨267, true, (179859/1000000)⟩⟩, ⟨.polynomial 96, [70, 37, 110, 45, 31, 89, 82], ⟨269, true, (117669/500000)⟩⟩, ⟨.polynomial 168, [117, 72, 5, 116, 32, 20, 100], ⟨346, true, (114787/1000000)⟩⟩, ⟨.polynomial 35, [124, 109, 56, 42, 85, 9, 83], ⟨47, true, (58403/200000)⟩⟩, ⟨.polynomial 169, [61, 109, 115, 123, 86, 10, 4], ⟨357, true, (320961/1000000)⟩⟩]
def state85 : List Endpoint := [⟨357, true, (320961/1000000)⟩, ⟨47, true, (58403/200000)⟩, ⟨346, true, (114787/1000000)⟩, ⟨269, true, (117669/500000)⟩, ⟨267, true, (179859/1000000)⟩, ⟨14, false, (479067/1000000)⟩, ⟨146, false, (274077/1000000)⟩, ⟨67, true, (114771/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨357, true, (320961/1000000)⟩, ⟨47, true, (58403/200000)⟩, ⟨346, true, (114787/1000000)⟩, ⟨269, true, (117669/500000)⟩, ⟨267, true, (179859/1000000)⟩, ⟨146, false, (274077/1000000)⟩, ⟨67, true, (114771/500000)⟩, ⟨389, true, (14837/31250)⟩, ⟨49, false, (38099/50000)⟩, ⟨138, false, (284523/500000)⟩, ⟨457, true, (22861/100000)⟩, ⟨136, true, (197869/1000000)⟩, ⟨18, false, (546411/1000000)⟩, ⟨589, true, (145553/1000000)⟩, ⟨489, true, (133733/1000000)⟩, ⟨579, true, (51573/500000)⟩, ⟨789, true, (31993/125000)⟩, ⟨679, true, (121663/1000000)⟩, ⟨479, true, (21491/100000)⟩, ⟨689, true, (239079/1000000)⟩, ⟨468, true, (99247/1000000)⟩, ⟨137, true, (25947/125000)⟩, ⟨27, true, (62393/250000)⟩, ⟨179, true, (23841/250000)⟩, ⟨379, true, (8023/50000)⟩, ⟨468, false, (188169/1000000)⟩, ⟨268, true, (149301/1000000)⟩, ⟨17, true, (5937/50000)⟩, ⟨14, true, (13487/40000)⟩, ⟨345, true, (6349/31250)⟩, ⟨25, true, (9499/25000)⟩, ⟨28, true, (57383/250000)⟩, ⟨169, true, (326977/1000000)⟩, ⟨156, true, (378017/1000000)⟩, ⟨378, true, (46481/125000)⟩, ⟨245, true, (374543/1000000)⟩, ⟨89, true, (774777/1000000)⟩, ⟨67, false, (55059/200000)⟩, ⟨18, true, (418217/1000000)⟩, ⟨49, true, (291777/500000)⟩, ⟨48, true, (70817/250000)⟩, ⟨39, true, (158293/250000)⟩, ⟨24, true, (79357/200000)⟩, ⟨678, true, (119957/1000000)⟩, ⟨37, true, (190981/500000)⟩, ⟨347, false, (451179/1000000)⟩, ⟨126, true, (64551/250000)⟩, ⟨16, true, (232217/1000000)⟩, ⟨236, true, (10717/100000)⟩, ⟨469, true, (252751/1000000)⟩, ⟨69, false, (508969/1000000)⟩, ⟨36, false, (348957/1000000)⟩, ⟨178, false, (126571/500000)⟩, ⟨367, true, (117203/1000000)⟩, ⟨134, false, (59449/100000)⟩, ⟨13, true, (60451/200000)⟩, ⟨36, true, (104599/500000)⟩, ⟨278, false, (574557/1000000)⟩, ⟨127, false, (301841/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 42, 50, 52, 53, 56, 59, 60, 61, 63, 64, 65, 66, 70, 71, 74, 75, 76, 78, 79, 81, 86, 87, 91, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 36, [40, 32, 14, 47, 39, 68, 65], ⟨146, true, (211349/1000000)⟩⟩, ⟨.polynomial 136, [30, 69, 74, 12, 76, 34, 6], ⟨358, true, (264349/1000000)⟩⟩, ⟨.polynomial 98, [44, 72, 37, 29, 32, 73, 60], ⟨45, true, (193331/500000)⟩⟩, ⟨.polynomial 37, [43, 26, 17, 30, 39, 74, 11], ⟨178, true, (150853/1000000)⟩⟩, ⟨.polynomial 137, [77, 25, 2, 75, 79, 74, 56], ⟨345, true, (207543/1000000)⟩⟩, ⟨.polynomial 170, [45, 22, 19, 11, 44, 48, 70], ⟨467, true, (40133/250000)⟩⟩, ⟨.polynomial 171, [60, 56, 34, 80, 61, 55, 38], ⟨34, false, (148959/250000)⟩⟩, ⟨.polynomial 172, [92, 74, 48], ⟨239, true, (56829/250000)⟩⟩]
def state86 : List Endpoint := [⟨239, true, (56829/250000)⟩, ⟨34, false, (148959/250000)⟩, ⟨467, true, (40133/250000)⟩, ⟨345, true, (207543/1000000)⟩, ⟨178, true, (150853/1000000)⟩, ⟨45, true, (193331/500000)⟩, ⟨358, true, (264349/1000000)⟩, ⟨146, true, (211349/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 43, [30, 88, 84], ⟨29, true, (108893/250000)⟩⟩, ⟨.polynomial 99, [65, 93, 11], ⟨34, true, (83397/200000)⟩⟩, ⟨.polynomial 138, [54, 47, 63], ⟨36, true, (22387/100000)⟩⟩, ⟨.polynomial 149, [62, 61, 85], ⟨39, false, (382463/500000)⟩⟩, ⟨.polynomial 101, [56, 92, 36], ⟨39, true, (317711/500000)⟩⟩, ⟨.polynomial 173, [0, 78, 20], ⟨38, true, (134123/500000)⟩⟩, ⟨.polynomial 150, [98, 95, 34], ⟨48, true, (285247/1000000)⟩⟩, ⟨.polynomial 44, [16, 95, 33], ⟨49, true, (23997/40000)⟩⟩]
def state87 : List Endpoint := [⟨49, true, (23997/40000)⟩, ⟨48, true, (285247/1000000)⟩, ⟨38, true, (134123/500000)⟩, ⟨39, true, (317711/500000)⟩, ⟨39, false, (382463/500000)⟩, ⟨36, true, (22387/100000)⟩, ⟨34, true, (83397/200000)⟩, ⟨29, true, (108893/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 102, [99, 43, 86], ⟨15, true, (15237/50000)⟩⟩, ⟨.polynomial 123, [100, 97, 32], ⟨59, true, (144573/500000)⟩⟩, ⟨.polynomial 46, [24, 99, 61], ⟨78, true, (442499/1000000)⟩⟩, ⟨.polynomial 47, [25, 99, 36], ⟨69, true, (88841/200000)⟩⟩, ⟨.polynomial 124, [1, 100, 36], ⟨89, true, (791443/1000000)⟩⟩, ⟨.polynomial 151, [99, 25, 15], ⟨247, true, (433391/1000000)⟩⟩, ⟨.polynomial 104, [100, 25, 71], ⟨249, true, (581089/1000000)⟩⟩, ⟨.polynomial 105, [81, 80, 19], ⟨128, false, (145109/200000)⟩⟩]
def state88 : List Endpoint := [⟨128, false, (145109/200000)⟩, ⟨249, true, (581089/1000000)⟩, ⟨247, true, (433391/1000000)⟩, ⟨89, true, (791443/1000000)⟩, ⟨69, true, (88841/200000)⟩, ⟨78, true, (442499/1000000)⟩, ⟨59, true, (144573/500000)⟩, ⟨15, true, (15237/50000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 53, [50, 27, 43], ⟨289, true, (311859/500000)⟩⟩, ⟨.polynomial 174, [27, 36, 24], ⟨134, true, (104801/200000)⟩⟩, ⟨.polynomial 126, [28, 79, 20], ⟨347, true, (196261/500000)⟩⟩, ⟨.polynomial 55, [27, 48, 97], ⟨135, true, (621537/1000000)⟩⟩, ⟨.polynomial 58, [38, 99, 98], ⟨145, true, (41461/100000)⟩⟩, ⟨.polynomial 140, [34, 54, 97], ⟨148, false, (184623/500000)⟩⟩, ⟨.polynomial 59, [101, 48, 53], ⟨149, true, (201637/500000)⟩⟩, ⟨.polynomial 66, [14], ⟨13, true, (15237/50000)⟩⟩]
def state89 : List Endpoint := [⟨13, true, (15237/50000)⟩, ⟨149, true, (201637/500000)⟩, ⟨148, false, (184623/500000)⟩, ⟨145, true, (41461/100000)⟩, ⟨135, true, (621537/1000000)⟩, ⟨347, true, (196261/500000)⟩, ⟨134, true, (104801/200000)⟩, ⟨289, true, (311859/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨13, true, (15237/50000)⟩, ⟨149, true, (201637/500000)⟩, ⟨148, false, (184623/500000)⟩, ⟨145, true, (41461/100000)⟩, ⟨135, true, (621537/1000000)⟩, ⟨347, true, (196261/500000)⟩, ⟨134, true, (104801/200000)⟩, ⟨289, true, (311859/500000)⟩, ⟨128, false, (145109/200000)⟩, ⟨249, true, (581089/1000000)⟩, ⟨247, true, (433391/1000000)⟩, ⟨89, true, (791443/1000000)⟩, ⟨69, true, (88841/200000)⟩, ⟨78, true, (442499/1000000)⟩, ⟨59, true, (144573/500000)⟩, ⟨15, true, (15237/50000)⟩, ⟨49, true, (23997/40000)⟩, ⟨48, true, (285247/1000000)⟩, ⟨38, true, (134123/500000)⟩, ⟨39, true, (317711/500000)⟩, ⟨39, false, (382463/500000)⟩, ⟨36, true, (22387/100000)⟩, ⟨34, true, (83397/200000)⟩, ⟨29, true, (108893/250000)⟩, ⟨239, true, (56829/250000)⟩, ⟨34, false, (148959/250000)⟩, ⟨345, true, (207543/1000000)⟩, ⟨45, true, (193331/500000)⟩, ⟨146, true, (211349/1000000)⟩, ⟨357, true, (320961/1000000)⟩, ⟨47, true, (58403/200000)⟩, ⟨346, true, (114787/1000000)⟩, ⟨269, true, (117669/500000)⟩, ⟨267, true, (179859/1000000)⟩, ⟨67, true, (114771/500000)⟩, ⟨49, false, (38099/50000)⟩, ⟨138, false, (284523/500000)⟩, ⟨457, true, (22861/100000)⟩, ⟨136, true, (197869/1000000)⟩, ⟨18, false, (546411/1000000)⟩, ⟨589, true, (145553/1000000)⟩, ⟨489, true, (133733/1000000)⟩, ⟨468, true, (99247/1000000)⟩, ⟨137, true, (25947/125000)⟩, ⟨27, true, (62393/250000)⟩, ⟨268, true, (149301/1000000)⟩, ⟨17, true, (5937/50000)⟩, ⟨14, true, (13487/40000)⟩, ⟨28, true, (57383/250000)⟩, ⟨378, true, (46481/125000)⟩, ⟨18, true, (418217/1000000)⟩, ⟨678, true, (119957/1000000)⟩, ⟨347, false, (451179/1000000)⟩, ⟨126, true, (64551/250000)⟩, ⟨16, true, (232217/1000000)⟩, ⟨236, true, (10717/100000)⟩, ⟨69, false, (508969/1000000)⟩, ⟨457, false, (3939/12500)⟩, ⟨27, false, (39107/125000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨358, false, (54451/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 52, 53, 54, 58, 59, 60, 63, 66, 70, 75, 77, 78, 79, 80, 82, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 67, [3], ⟨134, false, (58539/100000)⟩⟩, ⟨.polynomial 67, [7], ⟨145, false, (95199/200000)⟩⟩, ⟨.polynomial 141, [28], ⟨135, false, (792457/1000000)⟩⟩, ⟨.polynomial 141, [7], ⟨345, false, (378463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [69, 78, 82, 48, 87, 24], ⟨37, false, (462383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [70, 79, 83, 49, 53, 68], ⟨78, false, (242621/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [71, 80, 84, 50, 27, 61, 78], ⟨367, true, (120039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [72, 81, 85, 51, 26, 31], ⟨379, true, (160837/1000000)⟩⟩]
def state90 : List Endpoint := [⟨379, true, (160837/1000000)⟩, ⟨367, true, (120039/1000000)⟩, ⟨78, false, (242621/500000)⟩, ⟨37, false, (462383/1000000)⟩, ⟨345, false, (378463/1000000)⟩, ⟨135, false, (792457/1000000)⟩, ⟨145, false, (95199/200000)⟩, ⟨134, false, (58539/100000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [73, 82, 86, 52, 24, 17], ⟨479, true, (55043/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [74, 83, 87, 53, 21, 41], ⟨679, true, (31671/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [75, 84, 88, 54, 21, 17], ⟨789, true, (263823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 42, 93, 32, 26, 15, 14], ⟨156, true, (395467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [51, 78, 91, 66, 39, 15, 83], ⟨456, true, (4943/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [69, 3, 91, 47, 30, 55, 54], ⟨478, true, (32219/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [8, 65, 93, 48, 95, 78], ⟨56, false, (454627/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [9, 66, 94, 49, 38, 89, 76], ⟨269, false, (39337/125000)⟩⟩]
def state91 : List Endpoint := [⟨269, false, (39337/125000)⟩, ⟨56, false, (454627/1000000)⟩, ⟨478, true, (32219/200000)⟩, ⟨456, true, (4943/25000)⟩, ⟨156, true, (395467/1000000)⟩, ⟨789, true, (263823/1000000)⟩, ⟨679, true, (31671/250000)⟩, ⟨479, true, (55043/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,8, false⟩, [10, 67, 95, 50, 34, 65], ⟨368, true, (6879/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [11, 68, 96, 51, 34, 3], ⟨468, true, (101391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [12, 69, 97, 52, 34, 9, 59], ⟨469, true, (265547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [13, 70, 98, 53, 30, 8], ⟨689, true, (30777/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 0, 32, 99, 103, 97, 44], ⟨236, true, (26959/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [84, 10, 99, 34, 84], ⟨78, false, (485137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [85, 11, 100, 35, 105, 99, 46], ⟨237, true, (16359/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,9, false⟩, [86, 12, 101, 36, 37, 63], ⟨579, true, (106679/1000000)⟩⟩]
def state92 : List Endpoint := [⟨579, true, (106679/1000000)⟩, ⟨237, true, (16359/100000)⟩, ⟨78, false, (485137/1000000)⟩, ⟨236, true, (26959/250000)⟩, ⟨689, true, (30777/125000)⟩, ⟨469, true, (265547/1000000)⟩, ⟨468, true, (101391/1000000)⟩, ⟨368, true, (6879/50000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [32, 90, 69, 77, 34, 93, 10], ⟨467, true, (5027/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [24, 53, 63, 56, 24], ⟨136, false, (129627/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [78, 1, 19, 57, 22, 83], ⟨456, false, (32707/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [24, 95, 70, 56, 87, 63], ⟨378, false, (467313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [64, 94, 11, 66, 33, 97, 14], ⟨467, true, (165629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [1, 80, 12, 22, 29, 75, 79], ⟨16, true, (60853/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [28, 98, 99, 67, 77, 45], ⟨17, true, (125417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [29, 99, 100, 68, 27, 30], ⟨347, false, (430587/1000000)⟩⟩]
def state93 : List Endpoint := [⟨347, false, (430587/1000000)⟩, ⟨17, true, (125417/1000000)⟩, ⟨16, true, (60853/250000)⟩, ⟨467, true, (165629/1000000)⟩, ⟨378, false, (467313/1000000)⟩, ⟨456, false, (32707/125000)⟩, ⟨136, false, (129627/500000)⟩, ⟨467, true, (5027/31250)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨347, false, (430587/1000000)⟩, ⟨17, true, (125417/1000000)⟩, ⟨16, true, (60853/250000)⟩, ⟨467, true, (165629/1000000)⟩, ⟨456, false, (32707/125000)⟩, ⟨136, false, (129627/500000)⟩, ⟨579, true, (106679/1000000)⟩, ⟨237, true, (16359/100000)⟩, ⟨78, false, (485137/1000000)⟩, ⟨236, true, (26959/250000)⟩, ⟨689, true, (30777/125000)⟩, ⟨469, true, (265547/1000000)⟩, ⟨468, true, (101391/1000000)⟩, ⟨368, true, (6879/50000)⟩, ⟨269, false, (39337/125000)⟩, ⟨56, false, (454627/1000000)⟩, ⟨478, true, (32219/200000)⟩, ⟨456, true, (4943/25000)⟩, ⟨156, true, (395467/1000000)⟩, ⟨789, true, (263823/1000000)⟩, ⟨679, true, (31671/250000)⟩, ⟨479, true, (55043/250000)⟩, ⟨379, true, (160837/1000000)⟩, ⟨367, true, (120039/1000000)⟩, ⟨37, false, (462383/1000000)⟩, ⟨345, false, (378463/1000000)⟩, ⟨135, false, (792457/1000000)⟩, ⟨145, false, (95199/200000)⟩, ⟨134, false, (58539/100000)⟩, ⟨13, true, (15237/50000)⟩, ⟨149, true, (201637/500000)⟩, ⟨148, false, (184623/500000)⟩, ⟨145, true, (41461/100000)⟩, ⟨135, true, (621537/1000000)⟩, ⟨134, true, (104801/200000)⟩, ⟨38, true, (134123/500000)⟩, ⟨39, true, (317711/500000)⟩, ⟨36, true, (22387/100000)⟩, ⟨34, true, (83397/200000)⟩, ⟨345, true, (207543/1000000)⟩, ⟨146, true, (211349/1000000)⟩, ⟨357, true, (320961/1000000)⟩, ⟨47, true, (58403/200000)⟩, ⟨346, true, (114787/1000000)⟩, ⟨269, true, (117669/500000)⟩, ⟨267, true, (179859/1000000)⟩, ⟨67, true, (114771/500000)⟩, ⟨49, false, (38099/50000)⟩, ⟨457, true, (22861/100000)⟩, ⟨136, true, (197869/1000000)⟩, ⟨268, true, (149301/1000000)⟩, ⟨27, false, (39107/125000)⟩, ⟨149, false, (247749545629/500000000000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 50, 51, 53, 54, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 77, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [27, 60, 61, 48, 39, 26], ⟨357, false, (442247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [28, 61, 62, 49, 35, 34], ⟨137, true, (27977/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [29, 62, 63, 50, 29], ⟨457, false, (57999/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [30, 63, 64, 51, 43, 21], ⟨167, true, (118559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,9, true⟩, [31, 64, 65, 52, 34, 63], ⟨179, true, (48481/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 0, 26, 66, 43, 34, 41], ⟨37, true, (38877/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 1, 27, 67, 18, 64, 16], ⟨678, true, (123399/1000000)⟩⟩, ⟨.polynomial 153, [44, 81, 50], ⟨34, true, (431657/1000000)⟩⟩]
def state94 : List Endpoint := [⟨34, true, (431657/1000000)⟩, ⟨678, true, (123399/1000000)⟩, ⟨37, true, (38877/100000)⟩, ⟨179, true, (48481/500000)⟩, ⟨167, true, (118559/1000000)⟩, ⟨457, false, (57999/200000)⟩, ⟨137, true, (27977/125000)⟩, ⟨357, false, (442247/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 2, [2, 78, 30], ⟨39, true, (642607/1000000)⟩⟩, ⟨.polynomial 142, [83, 80, 21], ⟨48, true, (287391/1000000)⟩⟩, ⟨.polynomial 69, [52, 80, 31], ⟨49, true, (605187/1000000)⟩⟩, ⟨.polynomial 70, [84, 12, 71], ⟨15, true, (311417/1000000)⟩⟩, ⟨.polynomial 127, [85, 82, 18], ⟨59, true, (292679/1000000)⟩⟩, ⟨.polynomial 71, [15, 84, 71], ⟨18, true, (107353/250000)⟩⟩, ⟨.polynomial 128, [60, 84, 34], ⟨69, true, (224613/500000)⟩⟩, ⟨.polynomial 129, [61, 86, 8], ⟨78, true, (445941/1000000)⟩⟩]
def state95 : List Endpoint := [⟨78, true, (445941/1000000)⟩, ⟨69, true, (224613/500000)⟩, ⟨18, true, (107353/250000)⟩, ⟨59, true, (292679/1000000)⟩, ⟨15, true, (311417/1000000)⟩, ⟨49, true, (605187/1000000)⟩, ⟨48, true, (287391/1000000)⟩, ⟨39, true, (642607/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 129, [24, 87, 9], ⟨67, false, (134369/500000)⟩⟩, ⟨.polynomial 110, [1, 87, 36], ⟨89, true, (200691/250000)⟩⟩, ⟨.polynomial 110, [73, 2, 88], ⟨789, false, (303019/1000000)⟩⟩, ⟨.polynomial 72, [87, 86, 36], ⟨245, true, (9593/25000)⟩⟩, ⟨.polynomial 73, [88, 64, 31], ⟨249, true, (118777/200000)⟩⟩, ⟨.polynomial 112, [66, 71, 14], ⟨278, true, (452559/1000000)⟩⟩, ⟨.polynomial 77, [65, 45, 25], ⟨347, true, (80091/200000)⟩⟩, ⟨.polynomial 77, [23, 46, 26], ⟨346, false, (144919/1000000)⟩⟩]
def state96 : List Endpoint := [⟨346, false, (144919/1000000)⟩, ⟨347, true, (80091/200000)⟩, ⟨278, true, (452559/1000000)⟩, ⟨249, true, (118777/200000)⟩, ⟨245, true, (9593/25000)⟩, ⟨789, false, (303019/1000000)⟩, ⟨89, true, (200691/250000)⟩, ⟨67, false, (134369/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 175, [67, 88, 35], ⟨349, true, (236667/500000)⟩⟩, ⟨.polynomial 143, [66, 23, 85], ⟨135, true, (637777/1000000)⟩⟩, ⟨.polynomial 78, [75, 39, 84], ⟨138, true, (428449/1000000)⟩⟩, ⟨.polynomial 113, [25, 49, 22], ⟨139, true, (96323/200000)⟩⟩, ⟨.polynomial 79, [51, 41, 21], ⟨378, true, (190509/500000)⟩⟩, ⟨.polynomial 176, [19, 101, 18, 15, 84], ⟨14, true, (170199/500000)⟩⟩, ⟨.polynomial 177, [105, 28, 59, 37, 54], ⟨123, true, (2388/15625)⟩⟩, ⟨.polynomial 178, [23, 54, 25, 74, 31], ⟨36, true, (27997/125000)⟩⟩]
def state97 : List Endpoint := [⟨36, true, (27997/125000)⟩, ⟨123, true, (2388/15625)⟩, ⟨14, true, (170199/500000)⟩, ⟨378, true, (190509/500000)⟩, ⟨139, true, (96323/200000)⟩, ⟨138, true, (428449/1000000)⟩, ⟨135, true, (637777/1000000)⟩, ⟨349, true, (236667/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨36, true, (27997/125000)⟩, ⟨123, true, (2388/15625)⟩, ⟨14, true, (170199/500000)⟩, ⟨378, true, (190509/500000)⟩, ⟨139, true, (96323/200000)⟩, ⟨138, true, (428449/1000000)⟩, ⟨135, true, (637777/1000000)⟩, ⟨349, true, (236667/500000)⟩, ⟨346, false, (144919/1000000)⟩, ⟨347, true, (80091/200000)⟩, ⟨278, true, (452559/1000000)⟩, ⟨249, true, (118777/200000)⟩, ⟨245, true, (9593/25000)⟩, ⟨789, false, (303019/1000000)⟩, ⟨89, true, (200691/250000)⟩, ⟨67, false, (134369/500000)⟩, ⟨78, true, (445941/1000000)⟩, ⟨69, true, (224613/500000)⟩, ⟨18, true, (107353/250000)⟩, ⟨59, true, (292679/1000000)⟩, ⟨15, true, (311417/1000000)⟩, ⟨49, true, (605187/1000000)⟩, ⟨48, true, (287391/1000000)⟩, ⟨39, true, (642607/1000000)⟩, ⟨34, true, (431657/1000000)⟩, ⟨678, true, (123399/1000000)⟩, ⟨37, true, (38877/100000)⟩, ⟨167, true, (118559/1000000)⟩, ⟨457, false, (57999/200000)⟩, ⟨357, false, (442247/1000000)⟩, ⟨347, false, (430587/1000000)⟩, ⟨467, true, (165629/1000000)⟩, ⟨456, false, (32707/125000)⟩, ⟨136, false, (129627/500000)⟩, ⟨78, false, (485137/1000000)⟩, ⟨236, true, (26959/250000)⟩, ⟨469, true, (265547/1000000)⟩, ⟨468, true, (101391/1000000)⟩, ⟨269, false, (39337/125000)⟩, ⟨56, false, (454627/1000000)⟩, ⟨478, true, (32219/200000)⟩, ⟨479, true, (55043/250000)⟩, ⟨367, true, (120039/1000000)⟩, ⟨345, false, (378463/1000000)⟩, ⟨135, false, (792457/1000000)⟩, ⟨145, false, (95199/200000)⟩, ⟨134, false, (58539/100000)⟩, ⟨13, true, (15237/50000)⟩, ⟨148, false, (184623/500000)⟩, ⟨145, true, (41461/100000)⟩, ⟨134, true, (104801/200000)⟩, ⟨38, true, (134123/500000)⟩, ⟨345, true, (207543/1000000)⟩, ⟨146, true, (211349/1000000)⟩, ⟨49, false, (38099/50000)⟩, ⟨457, true, (22861/100000)⟩, ⟨27, false, (39107/125000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨29, false, (1995421751/4000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 35, 36, 37, 40, 41, 43, 44, 46, 47, 48, 53, 55, 57, 58, 59, 60, 61, 63, 64, 66, 67, 71, 72, 79, 80, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 179, [1, 67, 35, 4, 33], ⟨239, true, (5103/20000)⟩⟩, ⟨.polynomial 180, [25, 50, 3, 53, 47], ⟨45, true, (42641/100000)⟩⟩, ⟨.polynomial 12, [52, 68, 70, 51, 50], ⟨345, true, (236403/1000000)⟩⟩, ⟨.polynomial 181, [71, 68, 10, 69, 46], ⟨489, true, (27833/200000)⟩⟩, ⟨.polynomial 182, [53, 41, 70, 57, 36], ⟨148, true, (235779/1000000)⟩⟩, ⟨.polynomial 86, [52, 54, 25, 55, 49], ⟨14, true, (4567/12500)⟩⟩, ⟨.polynomial 87, [0, 69, 26, 70, 51], ⟨17, true, (33057/250000)⟩⟩, ⟨.polynomial 17, [57, 70, 13, 71, 52], ⟨137, true, (226989/1000000)⟩⟩]
def state98 : List Endpoint := [⟨137, true, (226989/1000000)⟩, ⟨17, true, (33057/250000)⟩, ⟨14, true, (4567/12500)⟩, ⟨148, true, (235779/1000000)⟩, ⟨489, true, (27833/200000)⟩, ⟨345, true, (236403/1000000)⟩, ⟨45, true, (42641/100000)⟩, ⟨239, true, (5103/20000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 183, [14, 3, 13, 57, 54], ⟨158, true, (560333/1000000)⟩⟩, ⟨.polynomial 184, [1, 4, 14, 73, 55], ⟨178, true, (159491/1000000)⟩⟩, ⟨.polynomial 185, [45, 46, 80, 77, 18], ⟨269, true, (128639/500000)⟩⟩, ⟨.polynomial 185, [46, 47, 81, 78, 49], ⟨346, true, (118477/1000000)⟩⟩, ⟨.polynomial 116, [28, 81, 84, 22, 25], ⟨27, true, (275759/1000000)⟩⟩, ⟨.polynomial 116, [29, 82, 85, 23, 69], ⟨789, true, (267089/1000000)⟩⟩, ⟨.polynomial 186, [48, 44, 40, 54, 17], ⟨47, false, (383879/1000000)⟩⟩, ⟨.polynomial 187, [41, 5, 8, 18, 49], ⟨137, true, (231659/1000000)⟩⟩]
def state99 : List Endpoint := [⟨137, true, (231659/1000000)⟩, ⟨47, false, (383879/1000000)⟩, ⟨789, true, (267089/1000000)⟩, ⟨27, true, (275759/1000000)⟩, ⟨346, true, (118477/1000000)⟩, ⟨269, true, (128639/500000)⟩, ⟨178, true, (159491/1000000)⟩, ⟨158, true, (560333/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 188, [90, 56, 32, 71, 1], ⟨578, true, (304597/1000000)⟩⟩, ⟨.polynomial 189, [91, 3, 89, 0, 51], ⟨579, true, (109591/1000000)⟩⟩, ⟨.polynomial 190, [2, 58, 21, 82, 48], ⟨178, true, (42241/250000)⟩⟩, ⟨.polynomial 191, [83, 1, 60, 82, 47], ⟨179, true, (105753/1000000)⟩⟩, ⟨.polynomial 144, [42, 45, 93, 60, 54], ⟨468, true, (51991/500000)⟩⟩, ⟨.polynomial 117, [44, 90, 93, 20, 82], ⟨379, true, (33473/200000)⟩⟩, ⟨.polynomial 21, [43, 91, 94, 33, 83], ⟨479, true, (223539/1000000)⟩⟩, ⟨.polynomial 133, [40, 92, 95, 12, 84], ⟨679, true, (131711/1000000)⟩⟩]
def state100 : List Endpoint := [⟨679, true, (131711/1000000)⟩, ⟨479, true, (223539/1000000)⟩, ⟨379, true, (33473/200000)⟩, ⟨468, true, (51991/500000)⟩, ⟨179, true, (105753/1000000)⟩, ⟨178, true, (42241/250000)⟩, ⟨579, true, (109591/1000000)⟩, ⟨578, true, (304597/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨679, true, (131711/1000000)⟩, ⟨479, true, (223539/1000000)⟩, ⟨379, true, (33473/200000)⟩, ⟨468, true, (51991/500000)⟩, ⟨179, true, (105753/1000000)⟩, ⟨178, true, (42241/250000)⟩, ⟨137, true, (231659/1000000)⟩, ⟨47, false, (383879/1000000)⟩, ⟨27, true, (275759/1000000)⟩, ⟨346, true, (118477/1000000)⟩, ⟨158, true, (560333/1000000)⟩, ⟨17, true, (33057/250000)⟩, ⟨14, true, (4567/12500)⟩, ⟨489, true, (27833/200000)⟩, ⟨345, true, (236403/1000000)⟩, ⟨45, true, (42641/100000)⟩, ⟨239, true, (5103/20000)⟩, ⟨36, true, (27997/125000)⟩, ⟨378, true, (190509/500000)⟩, ⟨139, true, (96323/200000)⟩, ⟨135, true, (637777/1000000)⟩, ⟨347, true, (80091/200000)⟩, ⟨249, true, (118777/200000)⟩, ⟨245, true, (9593/25000)⟩, ⟨89, true, (200691/250000)⟩, ⟨67, false, (134369/500000)⟩, ⟨78, true, (445941/1000000)⟩, ⟨69, true, (224613/500000)⟩, ⟨18, true, (107353/250000)⟩, ⟨59, true, (292679/1000000)⟩, ⟨15, true, (311417/1000000)⟩, ⟨49, true, (605187/1000000)⟩, ⟨48, true, (287391/1000000)⟩, ⟨39, true, (642607/1000000)⟩, ⟨34, true, (431657/1000000)⟩, ⟨678, true, (123399/1000000)⟩, ⟨37, true, (38877/100000)⟩, ⟨167, true, (118559/1000000)⟩, ⟨357, false, (442247/1000000)⟩, ⟨347, false, (430587/1000000)⟩, ⟨467, true, (165629/1000000)⟩, ⟨78, false, (485137/1000000)⟩, ⟨469, true, (265547/1000000)⟩, ⟨56, false, (454627/1000000)⟩, ⟨367, true, (120039/1000000)⟩, ⟨135, false, (792457/1000000)⟩, ⟨134, false, (58539/100000)⟩, ⟨13, true, (15237/50000)⟩, ⟨145, true, (41461/100000)⟩, ⟨38, true, (134123/500000)⟩, ⟨49, false, (38099/50000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨129, false, (10178753527/20000000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 15, 17, 18, 20, 21, 22, 23, 24, 27, 28, 30, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 58, 60, 63, 66, 68, 70, 71, 73, 75, 78, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 22, [29, 13, 24, 58, 50], ⟨589, true, (151431/1000000)⟩⟩, ⟨.polynomial 192, [10, 12, 41, 48, 45, 13, 40], ⟨16, true, (127729/500000)⟩⟩, ⟨.polynomial 193, [59, 19, 8, 69, 23, 0, 27], ⟨134, true, (538343/1000000)⟩⟩, ⟨.polynomial 193, [60, 20, 9, 70, 24, 1, 49], ⟨67, true, (12357/50000)⟩⟩, ⟨.polynomial 193, [50, 29, 61, 21, 10, 71, 25], ⟨16, false, (28703/100000)⟩⟩, ⟨.polynomial 163, [53, 70, 15, 72, 64, 3, 48], ⟨148, true, (125847/500000)⟩⟩, ⟨.polynomial 164, [65, 33, 5, 73, 64, 71, 49], ⟨489, true, (17737/125000)⟩⟩, ⟨.polynomial 90, [30, 71, 65, 15, 29, 73, 14], ⟨259, true, (75911/250000)⟩⟩]
def state101 : List Endpoint := [⟨259, true, (75911/250000)⟩, ⟨489, true, (17737/125000)⟩, ⟨148, true, (125847/500000)⟩, ⟨16, false, (28703/100000)⟩, ⟨67, true, (12357/50000)⟩, ⟨134, true, (538343/1000000)⟩, ⟨16, true, (127729/500000)⟩, ⟨589, true, (151431/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 194, [22, 19, 56, 44, 5, 74, 53], ⟨47, true, (153013/500000)⟩⟩, ⟨.polynomial 119, [68, 73, 2, 75, 67, 35, 16], ⟨589, true, (82471/500000)⟩⟩, ⟨.polynomial 195, [65, 1, 13, 21, 4, 6, 51], ⟨146, true, (26903/125000)⟩⟩, ⟨.polynomial 196, [25, 39, 59, 60, 31, 43, 57], ⟨58, true, (676511/1000000)⟩⟩, ⟨.polynomial 165, [69, 61, 18, 44, 33, 40, 58], ⟨78, true, (450099/1000000)⟩⟩, ⟨.polynomial 165, [59, 54, 70, 62, 19, 45, 34], ⟨18, false, (480631/1000000)⟩⟩, ⟨.polynomial 197, [71, 38, 18, 46, 15, 42, 55], ⟨149, true, (207199/500000)⟩⟩, ⟨.polynomial 25, [63, 76, 71, 37, 72, 7, 67], ⟨457, true, (239771/1000000)⟩⟩]
def state102 : List Endpoint := [⟨457, true, (239771/1000000)⟩, ⟨149, true, (207199/500000)⟩, ⟨18, false, (480631/1000000)⟩, ⟨78, true, (450099/1000000)⟩, ⟨58, true, (676511/1000000)⟩, ⟨146, true, (26903/125000)⟩, ⟨589, true, (82471/500000)⟩, ⟨47, true, (153013/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 145, [69, 62, 48, 35, 9, 63, 47], ⟨138, false, (257129/500000)⟩⟩, ⟨.polynomial 167, [70, 56, 49, 19, 10, 53, 35], ⟨49, false, (27219/40000)⟩⟩, ⟨.polynomial 135, [6, 20, 8, 54, 47, 36, 71], ⟨357, true, (171543/500000)⟩⟩, ⟨.polynomial 198, [67, 37, 13, 0, 78, 25, 58], ⟨158, true, (617461/1000000)⟩⟩, ⟨.polynomial 199, [18, 22, 57, 53, 31, 80, 45], ⟨139, true, (15261/31250)⟩⟩, ⟨.polynomial 29, [76, 54, 86, 0, 49, 81, 16], ⟨389, true, (126393/250000)⟩⟩, ⟨.polynomial 200, [33, 0, 27, 55, 50, 24, 63], ⟨139, true, (254873/500000)⟩⟩, ⟨.polynomial 95, [58, 56, 10, 83, 88, 25, 48], ⟨389, true, (31797/62500)⟩⟩]
def state103 : List Endpoint := [⟨389, true, (31797/62500)⟩, ⟨139, true, (254873/500000)⟩, ⟨389, true, (126393/250000)⟩, ⟨139, true, (15261/31250)⟩, ⟨158, true, (617461/1000000)⟩, ⟨357, true, (171543/500000)⟩, ⟨49, false, (27219/40000)⟩, ⟨138, false, (257129/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨389, true, (31797/62500)⟩, ⟨139, true, (254873/500000)⟩, ⟨158, true, (617461/1000000)⟩, ⟨49, false, (27219/40000)⟩, ⟨138, false, (257129/500000)⟩, ⟨457, true, (239771/1000000)⟩, ⟨149, true, (207199/500000)⟩, ⟨18, false, (480631/1000000)⟩, ⟨146, true, (26903/125000)⟩, ⟨489, true, (17737/125000)⟩, ⟨148, true, (125847/500000)⟩, ⟨16, true, (127729/500000)⟩, ⟨679, true, (131711/1000000)⟩, ⟨468, true, (51991/500000)⟩, ⟨179, true, (105753/1000000)⟩, ⟨346, true, (118477/1000000)⟩, ⟨17, true, (33057/250000)⟩, ⟨14, true, (4567/12500)⟩, ⟨45, true, (42641/100000)⟩, ⟨239, true, (5103/20000)⟩, ⟨36, true, (27997/125000)⟩, ⟨135, true, (637777/1000000)⟩, ⟨347, true, (80091/200000)⟩, ⟨67, false, (134369/500000)⟩, ⟨15, true, (311417/1000000)⟩, ⟨49, true, (605187/1000000)⟩, ⟨48, true, (287391/1000000)⟩, ⟨39, true, (642607/1000000)⟩, ⟨34, true, (431657/1000000)⟩, ⟨678, true, (123399/1000000)⟩, ⟨37, true, (38877/100000)⟩, ⟨357, false, (442247/1000000)⟩, ⟨347, false, (430587/1000000)⟩, ⟨78, false, (485137/1000000)⟩, ⟨469, true, (265547/1000000)⟩, ⟨367, true, (120039/1000000)⟩, ⟨135, false, (792457/1000000)⟩, ⟨134, false, (58539/100000)⟩, ⟨13, true, (15237/50000)⟩, ⟨145, true, (41461/100000)⟩, ⟨289, false, (4903008841/6250000000)⟩, ⟨89, false, (21049/25000)⟩, ⟨58, false, (21049/25000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 4, 6, 7, 8, 9, 10, 13, 17, 18, 22, 24, 27, 28, 33, 35, 36, 39, 40, 41, 44, 45, 49, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 68, 69, 70, 71, 72, 75, 77, 78, 79, 80, 81, 83, 84, 86, 87, 89, 90, 91] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 30, [11, 46, 43, 18, 50, 39, 7], ⟨456, true, (212163/1000000)⟩⟩, ⟨.polynomial 146, [21, 46, 36, 18, 31, 9, 38], ⟨67, true, (253437/1000000)⟩⟩, ⟨.polynomial 146, [22, 47, 37, 19, 32, 10, 25], ⟨134, true, (552061/1000000)⟩⟩, ⟨.polynomial 146, [26, 40, 23, 48, 38, 20, 33], ⟨146, false, (238263/1000000)⟩⟩, ⟨.polynomial 201, [24, 10, 51, 21, 31, 12, 41], ⟨69, true, (452857/1000000)⟩⟩, ⟨.polynomial 202, [26, 57, 29, 20, 43, 4, 1], ⟨35, true, (675151/1000000)⟩⟩, ⟨.polynomial 168, [55, 40, 6, 54, 25, 19, 46], ⟨346, true, (31403/250000)⟩⟩, ⟨.polynomial 35, [1, 52, 31, 29, 45, 12, 43], ⟨47, true, (164403/500000)⟩⟩]
def state104 : List Endpoint := [⟨47, true, (164403/500000)⟩, ⟨346, true, (31403/250000)⟩, ⟨35, true, (675151/1000000)⟩, ⟨69, true, (452857/1000000)⟩, ⟨146, false, (238263/1000000)⟩, ⟨134, true, (552061/1000000)⟩, ⟨67, true, (253437/1000000)⟩, ⟨456, true, (212163/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 203, [19, 17, 51, 33, 58, 14, 15], ⟨469, true, (272703/1000000)⟩⟩, ⟨.polynomial 204, [7, 11, 38, 33, 59, 53, 42], ⟨156, true, (419603/1000000)⟩⟩, ⟨.polynomial 169, [38, 54, 7, 61, 48, 15, 41], ⟨14, true, (74417/200000)⟩⟩, ⟨.polynomial 205, [53, 7, 57, 22, 37, 1, 54], ⟨45, false, (604949/1000000)⟩⟩, ⟨.polynomial 205, [30, 55, 58, 23, 38, 2, 8], ⟨58, true, (48267/62500)⟩⟩, ⟨.polynomial 36, [54, 9, 22, 24, 38, 56, 39], ⟨169, false, (376063/1000000)⟩⟩, ⟨.polynomial 206, [60, 30, 1, 59, 40, 58, 2], ⟨178, true, (183231/1000000)⟩⟩, ⟨.polynomial 207, [67, 29, 6, 31, 10, 60, 18], ⟨167, true, (25867/200000)⟩⟩]
def state105 : List Endpoint := [⟨167, true, (25867/200000)⟩, ⟨178, true, (183231/1000000)⟩, ⟨169, false, (376063/1000000)⟩, ⟨58, true, (48267/62500)⟩, ⟨45, false, (604949/1000000)⟩, ⟨14, true, (74417/200000)⟩, ⟨156, true, (419603/1000000)⟩, ⟨469, true, (272703/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨167, true, (25867/200000)⟩, ⟨178, true, (183231/1000000)⟩, ⟨169, false, (376063/1000000)⟩, ⟨14, true, (74417/200000)⟩, ⟨469, true, (272703/1000000)⟩, ⟨47, true, (164403/500000)⟩, ⟨346, true, (31403/250000)⟩, ⟨139, true, (254873/500000)⟩, ⟨138, false, (257129/500000)⟩, ⟨149, true, (207199/500000)⟩, ⟨489, true, (17737/125000)⟩, ⟨148, true, (125847/500000)⟩, ⟨679, true, (131711/1000000)⟩, ⟨468, true, (51991/500000)⟩, ⟨179, true, (105753/1000000)⟩, ⟨17, true, (33057/250000)⟩, ⟨347, true, (80091/200000)⟩, ⟨67, false, (134369/500000)⟩, ⟨49, true, (605187/1000000)⟩, ⟨48, true, (287391/1000000)⟩, ⟨34, true, (431657/1000000)⟩, ⟨347, false, (430587/1000000)⟩, ⟨367, true, (120039/1000000)⟩, ⟨134, false, (58539/100000)⟩, ⟨13, true, (15237/50000)⟩, ⟨89, false, (21049/25000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 5, 7, 8, 9, 17, 20, 22, 25, 26, 28, 29, 30, 32, 38, 39, 41, 42, 44, 48, 51, 53, 54, 57, 59, 61, 63, 66] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 208, [6, 1, 22, 11, 16, 26, 8], ⟨467, true, (87963/500000)⟩⟩, ⟨.polynomial 209, [7, 15, 0, 8, 23, 10, 22], ⟨169, true, (88661/250000)⟩⟩, ⟨.polynomial 210, [22, 2, 5, 24, 26, 1, 25], ⟨67, true, (263251/1000000)⟩⟩, ⟨.polynomial 210, [26, 20, 23, 3, 27, 2, 25], ⟨14, false, (199421/500000)⟩⟩, ⟨.polynomial 210, [27, 21, 24, 4, 7, 26, 28], ⟨467, false, (93233/500000)⟩⟩, ⟨.polynomial 170, [30, 0, 24, 17, 15, 2, 23], ⟨678, false, (135149/1000000)⟩⟩, ⟨.polynomial 211, [33, 35, 21, 19, 11, 32, 0], ⟨14, true, (391991/1000000)⟩⟩, ⟨.polynomial 211, [3, 1, 34, 36, 22, 20, 33], ⟨47, false, (338761/1000000)⟩⟩]
def state106 : List Endpoint := [⟨47, false, (338761/1000000)⟩, ⟨14, true, (391991/1000000)⟩, ⟨678, false, (135149/1000000)⟩, ⟨467, false, (93233/500000)⟩, ⟨14, false, (199421/500000)⟩, ⟨67, true, (263251/1000000)⟩, ⟨169, true, (88661/250000)⟩, ⟨467, true, (87963/500000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 171, [28, 6, 1, 36, 32, 12, 31], ⟨69, true, (232873/500000)⟩⟩, ⟨.polynomial 212, [1, 11, 36, 0, 24, 13, 21], ⟨14, false, (364603/1000000)⟩⟩]
def state107 : List Endpoint := [⟨14, false, (364603/1000000)⟩, ⟨69, true, (232873/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  exact false_of_endpoints (index := areaIndex (0,4,1))
    (l := 3) (u := 0) (low := (391991/1000000)) (high := (364603/1000000))
    hstate107 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmpmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmppmm
