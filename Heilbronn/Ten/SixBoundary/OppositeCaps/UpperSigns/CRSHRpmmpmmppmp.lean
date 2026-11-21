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

/-! The scalar contradiction of the CR/SH route Rpmmpmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmppmp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨349, false, (80531541847/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨125, false, (165531529323/200000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (2323/3125)⟩, ⟨238, false, (254305779/625000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (1476338863/12500000000)⟩, ⟨35, true, (26547/50000)⟩, ⟨34, true, (14207848961/50000000000)⟩, ⟨29, true, (50794910313/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87466894899/500000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (10998515797/20000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (2323/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((2323/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (254305779/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((254305779/625000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,4) true (389181593463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((389181593463/500000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (89999751757/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-89999751757/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (14207848961/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-14207848961/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (50794910313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-50794910313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (87466894899/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-87466894899/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (-1,[46, 239]), (1,[26, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 67, 41], ⟨39, true, (304107/1000000)⟩⟩, ⟨.polynomial 1, [1, 37, 29], ⟨479, false, (181963/500000)⟩⟩, ⟨.polynomial 2, [87, 77, 84, 81, 25], ⟨13, true, (21833/200000)⟩⟩, ⟨.polynomial 3, [88, 56, 84, 67, 16], ⟨28, true, (49767/500000)⟩⟩, ⟨.polynomial 4, [88, 60, 86, 62, 15], ⟨29, true, (20829/200000)⟩⟩, ⟨.polynomial 5, [69, 63, 68, 64, 11], ⟨234, true, (103301/1000000)⟩⟩, ⟨.polynomial 6, [65, 43, 64, 44, 18], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [59, 45, 56, 47, 12], ⟨148, true, (28199/200000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (28199/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨234, true, (103301/1000000)⟩, ⟨29, true, (20829/200000)⟩, ⟨28, true, (49767/500000)⟩, ⟨13, true, (21833/200000)⟩, ⟨479, false, (181963/500000)⟩, ⟨39, true, (304107/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 48, 83, 69, 17], ⟨14, true, (91521/500000)⟩⟩, ⟨.polynomial 9, [61, 42, 56, 45, 10], ⟨137, true, (78861/500000)⟩⟩, ⟨.polynomial 10, [74, 3, 63, 59, 12], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 11, [6, 46, 81, 69, 31], ⟨129, true, (111727/1000000)⟩⟩, ⟨.polynomial 12, [85, 5, 78, 49, 32], ⟨589, true, (112369/1000000)⟩⟩, ⟨.polynomial 13, [71, 54, 67, 61, 26], ⟨479, true, (121729/1000000)⟩⟩, ⟨.polynomial 14, [44, 72, 41, 74, 43, 3, 25], ⟨689, true, (138771/1000000)⟩⟩, ⟨.polynomial 15, [45, 73, 49, 3, 7, 70, 21], ⟨146, true, (130449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (130449/1000000)⟩, ⟨689, true, (138771/1000000)⟩, ⟨479, true, (121729/1000000)⟩, ⟨589, true, (112369/1000000)⟩, ⟨129, true, (111727/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨137, true, (78861/500000)⟩, ⟨14, true, (91521/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 59, 82, 81, 11, 60, 22], ⟨36, true, (11913/125000)⟩⟩, ⟨.polynomial 17, [47, 16, 86, 63, 88, 60, 19], ⟨16, true, (116197/1000000)⟩⟩, ⟨.polynomial 18, [43, 9, 85, 2, 86, 54, 18], ⟨67, true, (50099/500000)⟩⟩, ⟨.polynomial 19, [60, 80, 73, 71, 82, 55, 19], ⟨237, true, (196363/1000000)⟩⟩, ⟨.polynomial 20, [45, 81, 74, 4, 75, 56, 20], ⟨267, true, (2271/15625)⟩⟩, ⟨.polynomial 21, [100, 57, 96, 71, 18, 60, 24], ⟨47, true, (158373/1000000)⟩⟩, ⟨.polynomial 22, [105, 57, 97, 80, 104, 59, 31], ⟨49, true, (303363/1000000)⟩⟩, ⟨.polynomial 23, [99, 52, 16, 5, 0, 53, 38], ⟨146, true, (67653/500000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (67653/500000)⟩, ⟨49, true, (303363/1000000)⟩, ⟨47, true, (158373/1000000)⟩, ⟨267, true, (2271/15625)⟩, ⟨237, true, (196363/1000000)⟩, ⟨67, true, (50099/500000)⟩, ⟨16, true, (116197/1000000)⟩, ⟨36, true, (11913/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 52, 17, 96, 90, 60, 44], ⟨178, true, (119791/1000000)⟩⟩, ⟨.polynomial 25, [109, 50, 85, 92, 102, 79, 23], ⟨26, true, (118829/1000000)⟩⟩, ⟨.polynomial 26, [87, 51, 2, 80, 86, 54, 24], ⟨126, true, (86669/500000)⟩⟩, ⟨.polynomial 27, [1, 104, 87], ⟨24, true, (304829/1000000)⟩⟩, ⟨.polynomial 28, [6, 95, 14], ⟨49, true, (186551/500000)⟩⟩, ⟨.polynomial 29, [11, 98, 59], ⟨18, true, (302197/1000000)⟩⟩, ⟨.polynomial 30, [11, 97, 55], ⟨69, true, (143099/500000)⟩⟩, ⟨.polynomial 31, [11, 85, 72], ⟨239, true, (382363/1000000)⟩⟩]
def state3 : List Endpoint := [⟨239, true, (382363/1000000)⟩, ⟨69, true, (143099/500000)⟩, ⟨18, true, (302197/1000000)⟩, ⟨49, true, (186551/500000)⟩, ⟨24, true, (304829/1000000)⟩, ⟨126, true, (86669/500000)⟩, ⟨26, true, (118829/1000000)⟩, ⟨178, true, (119791/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 86, 57], ⟨269, true, (20709/62500)⟩⟩, ⟨.polynomial 33, [23, 74, 61], ⟨139, true, (171861/500000)⟩⟩, ⟨.polynomial 34, [78, 77, 19], ⟨389, true, (324771/1000000)⟩⟩, ⟨.polynomial 35, [71, 21, 63], ⟨149, true, (307729/1000000)⟩⟩, ⟨.polynomial 36, [111], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 37, [77], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 98, 115, 12, 33, 48], ⟨269, false, (615791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 90, 116, 22, 111, 29, 75], ⟨167, true, (100733/1000000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (100733/1000000)⟩, ⟨269, false, (615791/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (307729/1000000)⟩, ⟨389, true, (324771/1000000)⟩, ⟨139, true, (171861/500000)⟩, ⟨269, true, (20709/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (100733/1000000)⟩, ⟨269, false, (615791/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (307729/1000000)⟩, ⟨389, true, (324771/1000000)⟩, ⟨139, true, (171861/500000)⟩, ⟨269, true, (20709/62500)⟩, ⟨239, true, (382363/1000000)⟩, ⟨69, true, (143099/500000)⟩, ⟨18, true, (302197/1000000)⟩, ⟨49, true, (186551/500000)⟩, ⟨24, true, (304829/1000000)⟩, ⟨126, true, (86669/500000)⟩, ⟨178, true, (119791/1000000)⟩, ⟨146, true, (67653/500000)⟩, ⟨47, true, (158373/1000000)⟩, ⟨267, true, (2271/15625)⟩, ⟨237, true, (196363/1000000)⟩, ⟨16, true, (116197/1000000)⟩, ⟨689, true, (138771/1000000)⟩, ⟨589, true, (112369/1000000)⟩, ⟨129, true, (111727/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨137, true, (78861/500000)⟩, ⟨148, true, (28199/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨234, true, (103301/1000000)⟩, ⟨29, true, (20829/200000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨349, false, (80531541847/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨239, false, (2323/3125)⟩, ⟨238, false, (254305779/625000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨18, false, (374893/500000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨34, true, (14207848961/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87466894899/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 25, 27, 28, 29, 30, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 85, 87, 89, 91, 92, 93, 94, 97, 98, 100, 101, 102, 104, 106, 107, 109, 110, 112, 113, 114, 116, 117, 119, 120, 122, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [46, 57, 83, 85, 86, 61, 25], ⟨478, true, (126461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [45, 56, 81, 86, 13, 78, 75], ⟨247, true, (342037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [45, 56, 83, 21, 18, 61, 1], ⟨467, true, (53147/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [46, 57, 84, 22, 14, 7, 29], ⟨469, true, (82103/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [44, 67, 76, 22, 94, 7, 86], ⟨17, true, (11627/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,4, true⟩, [45, 68, 77, 23, 32, 43], ⟨247, false, (643869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [46, 69, 78, 24, 84, 41], ⟨278, false, (645157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,8, true⟩, [47, 70, 79, 25, 48, 38], ⟨378, false, (568257/1000000)⟩⟩]
def state5 : List Endpoint := [⟨378, false, (568257/1000000)⟩, ⟨278, false, (645157/1000000)⟩, ⟨247, false, (643869/1000000)⟩, ⟨17, true, (11627/100000)⟩, ⟨469, true, (82103/500000)⟩, ⟨467, true, (53147/500000)⟩, ⟨247, true, (342037/1000000)⟩, ⟨478, true, (126461/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [48, 71, 80, 26, 79, 13], ⟨789, true, (3983/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [48, 24, 22, 84, 45, 38], ⟨169, false, (9819/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [4, 7, 27, 85, 88, 78, 74], ⟨368, true, (23973/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [49, 7, 18, 86, 23, 39], ⟨26, true, (3159/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [50, 8, 19, 87, 88, 34], ⟨126, true, (182077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [51, 9, 20, 88, 36, 84], ⟨268, true, (114469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [52, 10, 21, 89, 52], ⟨469, false, (45163/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [52, 69, 1, 2, 92, 77, 76], ⟨456, true, (27851/200000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (27851/200000)⟩, ⟨469, false, (45163/100000)⟩, ⟨268, true, (114469/1000000)⟩, ⟨126, true, (182077/1000000)⟩, ⟨26, true, (3159/25000)⟩, ⟨368, true, (23973/200000)⟩, ⟨169, false, (9819/20000)⟩, ⟨789, true, (3983/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [53, 70, 2, 3, 14, 75, 15], ⟨467, true, (2001/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [54, 71, 3, 4, 91, 21, 43], ⟨469, true, (2491/12500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [19, 69, 90, 35, 95, 2, 78], ⟨457, true, (32019/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [20, 70, 91, 36, 93, 1], ⟨479, true, (134907/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [12, 72, 9, 86, 23, 15, 30], ⟨16, true, (17333/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 78, 80, 2, 33, 112, 111], ⟨27, true, (141109/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 79, 81, 3, 111, 110, 25], ⟨37, true, (20069/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [53, 80, 82, 4, 57, 25], ⟨347, false, (280831/500000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (280831/500000)⟩, ⟨37, true, (20069/62500)⟩, ⟨27, true, (141109/1000000)⟩, ⟨16, true, (17333/100000)⟩, ⟨479, true, (134907/1000000)⟩, ⟨457, true, (32019/250000)⟩, ⟨469, true, (2491/12500)⟩, ⟨467, true, (2001/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 77, 4, 83, 111, 3, 33], ⟨67, true, (72689/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 78, 5, 84, 111, 35, 104], ⟨78, true, (44359/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 79, 6, 85, 84, 80, 46], ⟨678, true, (5037/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [17, 78, 80, 27, 89, 11, 87], ⟨457, true, (27399/200000)⟩⟩, ⟨.polynomial 38, [114, 71], ⟨148, true, (165899/1000000)⟩⟩, ⟨.polynomial 39, [17, 116, 104], ⟨24, true, (7809/25000)⟩⟩, ⟨.polynomial 0, [7, 110, 93], ⟨39, true, (15847/31250)⟩⟩, ⟨.polynomial 40, [47, 111, 11], ⟨49, true, (9657/25000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (9657/25000)⟩, ⟨39, true, (15847/31250)⟩, ⟨24, true, (7809/25000)⟩, ⟨148, true, (165899/1000000)⟩, ⟨457, true, (27399/200000)⟩, ⟨678, true, (5037/50000)⟩, ⟨78, true, (44359/125000)⟩, ⟨67, true, (72689/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (9657/25000)⟩, ⟨39, true, (15847/31250)⟩, ⟨24, true, (7809/25000)⟩, ⟨148, true, (165899/1000000)⟩, ⟨457, true, (27399/200000)⟩, ⟨678, true, (5037/50000)⟩, ⟨78, true, (44359/125000)⟩, ⟨67, true, (72689/500000)⟩, ⟨347, false, (280831/500000)⟩, ⟨27, true, (141109/1000000)⟩, ⟨16, true, (17333/100000)⟩, ⟨479, true, (134907/1000000)⟩, ⟨469, true, (2491/12500)⟩, ⟨467, true, (2001/15625)⟩, ⟨456, true, (27851/200000)⟩, ⟨469, false, (45163/100000)⟩, ⟨268, true, (114469/1000000)⟩, ⟨368, true, (23973/200000)⟩, ⟨789, true, (3983/31250)⟩, ⟨278, false, (645157/1000000)⟩, ⟨17, true, (11627/100000)⟩, ⟨167, true, (100733/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (171861/500000)⟩, ⟨269, true, (20709/62500)⟩, ⟨239, true, (382363/1000000)⟩, ⟨178, true, (119791/1000000)⟩, ⟨689, true, (138771/1000000)⟩, ⟨589, true, (112369/1000000)⟩, ⟨129, true, (111727/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨349, false, (80531541847/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 25, 27, 32, 34, 35, 38, 39, 40, 46, 52, 53, 54, 55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 122, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [81, 20, 57], ⟨15, true, (30227/100000)⟩⟩, ⟨.polynomial 42, [11, 79, 55], ⟨18, true, (35933/100000)⟩⟩, ⟨.polynomial 43, [9, 79, 54], ⟨69, true, (165689/500000)⟩⟩, ⟨.polynomial 44, [76, 74, 17], ⟨245, true, (65051/200000)⟩⟩, ⟨.polynomial 45, [46, 77, 16], ⟨269, false, (291847/500000)⟩⟩, ⟨.polynomial 46, [72, 69, 18], ⟨347, true, (19629/62500)⟩⟩, ⟨.polynomial 47, [73, 69, 18], ⟨349, true, (1204/3125)⟩⟩, ⟨.polynomial 48, [71, 24, 12], ⟨378, true, (62721/200000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (62721/200000)⟩, ⟨349, true, (1204/3125)⟩, ⟨347, true, (19629/62500)⟩, ⟨269, false, (291847/500000)⟩, ⟨245, true, (65051/200000)⟩, ⟨69, true, (165689/500000)⟩, ⟨18, true, (35933/100000)⟩, ⟨15, true, (30227/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [25, 71, 36], ⟨389, true, (87909/250000)⟩⟩, ⟨.polynomial 50, [13, 68, 66], ⟨145, true, (64599/200000)⟩⟩, ⟨.polynomial 1, [69, 21, 63], ⟨149, true, (320907/1000000)⟩⟩, ⟨.polynomial 51, [32, 64, 63], ⟨169, true, (286733/1000000)⟩⟩, ⟨.polynomial 52, [39, 65, 30], ⟨189, true, (340247/1000000)⟩⟩, ⟨.polynomial 4, [15, 43, 98, 85, 56], ⟨29, true, (7153/62500)⟩⟩, ⟨.polynomial 5, [89, 86, 40, 45, 53], ⟨234, true, (483/4000)⟩⟩, ⟨.polynomial 53, [38, 5, 14, 83, 51], ⟨14, true, (63621/250000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (63621/250000)⟩, ⟨234, true, (483/4000)⟩, ⟨29, true, (7153/62500)⟩, ⟨189, true, (340247/1000000)⟩, ⟨169, true, (286733/1000000)⟩, ⟨149, true, (320907/1000000)⟩, ⟨145, true, (64599/200000)⟩, ⟨389, true, (87909/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [99, 41, 13, 89, 31], ⟨26, true, (34117/250000)⟩⟩, ⟨.polynomial 55, [99, 46, 93, 78, 63], ⟨489, true, (21921/200000)⟩⟩, ⟨.polynomial 10, [93, 0, 87, 84, 53], ⟨248, true, (108311/1000000)⟩⟩, ⟨.polynomial 11, [5, 8, 98, 91, 67], ⟨129, true, (120883/1000000)⟩⟩, ⟨.polynomial 12, [100, 2, 96, 80, 68], ⟨589, true, (22709/200000)⟩⟩, ⟨.polynomial 56, [93, 73, 91, 33, 16], ⟨479, true, (71163/500000)⟩⟩, ⟨.polynomial 57, [92, 50, 91, 74, 17], ⟨789, true, (26537/200000)⟩⟩, ⟨.polynomial 58, [86, 25, 20, 8, 24, 96, 65], ⟨36, true, (132679/1000000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (132679/1000000)⟩, ⟨789, true, (26537/200000)⟩, ⟨479, true, (71163/500000)⟩, ⟨589, true, (22709/200000)⟩, ⟨129, true, (120883/1000000)⟩, ⟨248, true, (108311/1000000)⟩, ⟨489, true, (21921/200000)⟩, ⟨26, true, (34117/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [22, 49, 11, 7, 103, 40, 68], ⟨126, true, (201327/1000000)⟩⟩, ⟨.polynomial 15, [79, 97, 83, 5, 28, 50, 64], ⟨146, true, (74633/500000)⟩⟩, ⟨.polynomial 60, [28, 89, 99, 27, 109, 52, 63], ⟨26, true, (13879/100000)⟩⟩, ⟨.polynomial 19, [89, 101, 97, 95, 53, 86, 60], ⟨237, true, (213843/1000000)⟩⟩, ⟨.polynomial 20, [80, 102, 98, 2, 53, 87, 61], ⟨267, true, (78689/500000)⟩⟩, ⟨.polynomial 61, [104, 41, 20, 102, 55, 87, 68], ⟨346, true, (99083/1000000)⟩⟩, ⟨.polynomial 21, [114, 89, 29, 24, 53, 34, 66], ⟨47, true, (105219/500000)⟩⟩, ⟨.polynomial 23, [113, 19, 13, 41, 31, 85, 75], ⟨146, true, (154213/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (154213/1000000)⟩, ⟨47, true, (105219/500000)⟩, ⟨346, true, (99083/1000000)⟩, ⟨267, true, (78689/500000)⟩, ⟨237, true, (213843/1000000)⟩, ⟨26, true, (13879/100000)⟩, ⟨146, true, (74633/500000)⟩, ⟨126, true, (201327/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [114, 85, 14, 52, 108, 91, 80], ⟨178, true, (123227/1000000)⟩⟩, ⟨.polynomial 62, [22, 50, 57, 91, 26, 87, 55], ⟨689, true, (73691/500000)⟩⟩, ⟨.polynomial 27, [7, 117, 107], ⟨24, true, (32479/100000)⟩⟩, ⟨.polynomial 63, [11, 118, 5], ⟨34, true, (162381/500000)⟩⟩, ⟨.polynomial 31, [8, 106, 98], ⟨239, true, (399843/1000000)⟩⟩, ⟨.polynomial 64, [110, 8, 50], ⟨247, true, (189221/500000)⟩⟩, ⟨.polynomial 65, [80, 108, 16], ⟨247, false, (80081/125000)⟩⟩, ⟨.polynomial 66, [10, 55, 44], ⟨278, true, (372587/1000000)⟩⟩]
def state13 : List Endpoint := [⟨278, true, (372587/1000000)⟩, ⟨247, false, (80081/125000)⟩, ⟨247, true, (189221/500000)⟩, ⟨239, true, (399843/1000000)⟩, ⟨34, true, (162381/500000)⟩, ⟨24, true, (32479/100000)⟩, ⟨689, true, (73691/500000)⟩, ⟨178, true, (123227/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨278, true, (372587/1000000)⟩, ⟨247, false, (80081/125000)⟩, ⟨247, true, (189221/500000)⟩, ⟨239, true, (399843/1000000)⟩, ⟨34, true, (162381/500000)⟩, ⟨24, true, (32479/100000)⟩, ⟨689, true, (73691/500000)⟩, ⟨178, true, (123227/1000000)⟩, ⟨146, true, (154213/1000000)⟩, ⟨47, true, (105219/500000)⟩, ⟨346, true, (99083/1000000)⟩, ⟨267, true, (78689/500000)⟩, ⟨126, true, (201327/1000000)⟩, ⟨36, true, (132679/1000000)⟩, ⟨789, true, (26537/200000)⟩, ⟨479, true, (71163/500000)⟩, ⟨589, true, (22709/200000)⟩, ⟨248, true, (108311/1000000)⟩, ⟨489, true, (21921/200000)⟩, ⟨14, true, (63621/250000)⟩, ⟨169, true, (286733/1000000)⟩, ⟨145, true, (64599/200000)⟩, ⟨378, true, (62721/200000)⟩, ⟨269, false, (291847/500000)⟩, ⟨245, true, (65051/200000)⟩, ⟨69, true, (165689/500000)⟩, ⟨18, true, (35933/100000)⟩, ⟨15, true, (30227/100000)⟩, ⟨148, true, (165899/1000000)⟩, ⟨678, true, (5037/50000)⟩, ⟨78, true, (44359/125000)⟩, ⟨347, false, (280831/500000)⟩, ⟨27, true, (141109/1000000)⟩, ⟨469, true, (2491/12500)⟩, ⟨467, true, (2001/15625)⟩, ⟨278, false, (645157/1000000)⟩, ⟨17, true, (11627/100000)⟩, ⟨139, true, (171861/500000)⟩, ⟨137, true, (78861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 24, 28, 30, 32, 35, 36, 37, 38, 39, 43, 45, 46, 48, 49, 52, 53, 59, 60, 64, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [11, 74, 57], ⟨269, true, (171689/500000)⟩⟩, ⟨.polynomial 35, [65, 16, 59], ⟨149, true, (164163/500000)⟩⟩, ⟨.polynomial 67, [22, 25], ⟨129, true, (123131/1000000)⟩⟩, ⟨.polynomial 36, [30], ⟨13, true, (30227/100000)⟩⟩, ⟨.polynomial 37, [25], ⟨134, false, (135401/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 15, 92, 18, 41, 43, 69], ⟨167, true, (20739/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [58, 68, 42, 91, 92, 72, 34], ⟨478, true, (65011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [56, 21, 88, 37, 97, 86, 10], ⟨237, true, (10873/50000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (10873/50000)⟩, ⟨478, true, (65011/500000)⟩, ⟨167, true, (20739/200000)⟩, ⟨134, false, (135401/200000)⟩, ⟨13, true, (30227/100000)⟩, ⟨129, true, (123131/1000000)⟩, ⟨149, true, (164163/500000)⟩, ⟨269, true, (171689/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 16, 20, 85, 53, 47], ⟨169, false, (245467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [10, 43, 20, 86, 88, 80, 31], ⟨368, true, (3907/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [57, 43, 9, 87, 27, 83], ⟨268, true, (116137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [58, 44, 10, 88, 58], ⟨469, false, (109899/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [58, 71, 1, 24, 36, 33, 78], ⟨456, true, (150907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [59, 72, 2, 25, 15, 77, 6], ⟨467, true, (133753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [60, 73, 3, 26, 90, 12, 32], ⟨469, true, (205197/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [38, 72, 89, 26, 39, 2, 80], ⟨457, true, (139231/1000000)⟩⟩]
def state15 : List Endpoint := [⟨457, true, (139231/1000000)⟩, ⟨469, true, (205197/1000000)⟩, ⟨467, true, (133753/1000000)⟩, ⟨456, true, (150907/1000000)⟩, ⟨469, false, (109899/250000)⟩, ⟨268, true, (116137/1000000)⟩, ⟨368, true, (3907/31250)⟩, ⟨169, false, (245467/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [39, 73, 90, 27, 92, 1], ⟨479, true, (143269/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [40, 74, 91, 28, 90, 23], ⟨789, true, (134057/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [53, 47, 7, 29, 94, 1, 36], ⟨469, true, (206917/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [63, 25, 18, 8, 108, 45, 102], ⟨16, true, (987/5000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [64, 2, 94, 20, 109, 46, 103], ⟨17, true, (4851/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [65, 3, 95, 21, 38, 68], ⟨247, false, (318709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [53, 8, 91, 32, 112, 27, 54], ⟨26, true, (69933/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 85, 87, 7, 27, 111, 19], ⟨37, true, (171701/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (171701/500000)⟩, ⟨26, true, (69933/500000)⟩, ⟨247, false, (318709/500000)⟩, ⟨17, true, (4851/40000)⟩, ⟨16, true, (987/5000)⟩, ⟨469, true, (206917/1000000)⟩, ⟨789, true, (134057/1000000)⟩, ⟨479, true, (143269/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [64, 86, 88, 8, 67, 19], ⟨347, false, (532077/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 83, 8, 89, 112, 5, 50], ⟨67, true, (160511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 84, 9, 90, 112, 52, 106], ⟨78, true, (37011/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 85, 10, 91, 90, 86, 33], ⟨678, true, (25549/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [19, 85, 86, 22, 49, 15, 93], ⟨457, true, (73769/500000)⟩⟩, ⟨.polynomial 39, [6, 116, 106], ⟨24, true, (162933/500000)⟩⟩, ⟨.polynomial 0, [6, 111, 97], ⟨39, true, (264701/500000)⟩⟩, ⟨.polynomial 40, [40, 112, 14], ⟨49, true, (446707/1000000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (446707/1000000)⟩, ⟨39, true, (264701/500000)⟩, ⟨24, true, (162933/500000)⟩, ⟨457, true, (73769/500000)⟩, ⟨678, true, (25549/250000)⟩, ⟨78, true, (37011/100000)⟩, ⟨67, true, (160511/1000000)⟩, ⟨347, false, (532077/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨49, true, (446707/1000000)⟩, ⟨39, true, (264701/500000)⟩, ⟨24, true, (162933/500000)⟩, ⟨457, true, (73769/500000)⟩, ⟨678, true, (25549/250000)⟩, ⟨78, true, (37011/100000)⟩, ⟨67, true, (160511/1000000)⟩, ⟨347, false, (532077/1000000)⟩, ⟨37, true, (171701/500000)⟩, ⟨247, false, (318709/500000)⟩, ⟨17, true, (4851/40000)⟩, ⟨16, true, (987/5000)⟩, ⟨469, true, (206917/1000000)⟩, ⟨789, true, (134057/1000000)⟩, ⟨479, true, (143269/1000000)⟩, ⟨467, true, (133753/1000000)⟩, ⟨456, true, (150907/1000000)⟩, ⟨469, false, (109899/250000)⟩, ⟨268, true, (116137/1000000)⟩, ⟨368, true, (3907/31250)⟩, ⟨237, true, (10873/50000)⟩, ⟨167, true, (20739/200000)⟩, ⟨134, false, (135401/200000)⟩, ⟨13, true, (30227/100000)⟩, ⟨129, true, (123131/1000000)⟩, ⟨269, true, (171689/500000)⟩, ⟨689, true, (73691/500000)⟩, ⟨178, true, (123227/1000000)⟩, ⟨146, true, (154213/1000000)⟩, ⟨346, true, (99083/1000000)⟩, ⟨589, true, (22709/200000)⟩, ⟨14, true, (63621/250000)⟩, ⟨278, false, (645157/1000000)⟩, ⟨139, true, (171861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89999751757/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 31, 38, 39, 40, 42, 48, 51, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [80, 10, 57], ⟨15, true, (12291/40000)⟩⟩, ⟨.polynomial 42, [12, 78, 55], ⟨18, true, (1917/5000)⟩⟩, ⟨.polynomial 43, [8, 78, 54], ⟨69, true, (346511/1000000)⟩⟩, ⟨.polynomial 68, [23, 72, 65], ⟨239, true, (20173/50000)⟩⟩, ⟨.polynomial 44, [76, 74, 20], ⟨245, true, (336907/1000000)⟩⟩, ⟨.polynomial 45, [47, 77, 17], ⟨269, false, (576057/1000000)⟩⟩, ⟨.polynomial 46, [35, 70, 21], ⟨347, true, (81459/250000)⟩⟩, ⟨.polynomial 47, [36, 70, 19], ⟨349, true, (399/1000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (399/1000)⟩, ⟨347, true, (81459/250000)⟩, ⟨269, false, (576057/1000000)⟩, ⟨245, true, (336907/1000000)⟩, ⟨239, true, (20173/50000)⟩, ⟨69, true, (346511/1000000)⟩, ⟨18, true, (1917/5000)⟩, ⟨15, true, (12291/40000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [72, 27, 12], ⟨378, true, (16011/50000)⟩⟩, ⟨.polynomial 49, [28, 72, 35], ⟨389, true, (182703/500000)⟩⟩, ⟨.polynomial 50, [13, 69, 67], ⟨145, true, (166769/500000)⟩⟩, ⟨.polynomial 1, [70, 25, 64], ⟨149, true, (329269/1000000)⟩⟩, ⟨.polynomial 51, [33, 65, 64], ⟨169, true, (57939/200000)⟩⟩, ⟨.polynomial 52, [40, 66, 26], ⟨189, true, (87571/250000)⟩⟩, ⟨.polynomial 4, [16, 38, 98, 85, 57], ⟨29, true, (60231/500000)⟩⟩, ⟨.polynomial 69, [46, 76, 96, 4, 64], ⟨148, true, (33833/200000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (33833/200000)⟩, ⟨29, true, (60231/500000)⟩, ⟨189, true, (87571/250000)⟩, ⟨169, true, (57939/200000)⟩, ⟨149, true, (329269/1000000)⟩, ⟨145, true, (166769/500000)⟩, ⟨389, true, (182703/500000)⟩, ⟨378, true, (16011/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [39, 5, 15, 83, 53], ⟨14, true, (67329/250000)⟩⟩, ⟨.polynomial 54, [99, 42, 14, 89, 34], ⟨26, true, (145951/1000000)⟩⟩, ⟨.polynomial 55, [99, 48, 93, 79, 64], ⟨489, true, (5499/50000)⟩⟩, ⟨.polynomial 10, [93, 0, 87, 85, 55], ⟨248, true, (54181/500000)⟩⟩, ⟨.polynomial 12, [99, 1, 95, 80, 68], ⟨589, true, (11367/100000)⟩⟩, ⟨.polynomial 56, [92, 73, 90, 33, 15], ⟨479, true, (72723/500000)⟩⟩, ⟨.polynomial 57, [91, 48, 90, 74, 16], ⟨789, true, (67917/500000)⟩⟩, ⟨.polynomial 70, [97, 20, 13, 5, 19, 100, 62], ⟨36, true, (17563/125000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (17563/125000)⟩, ⟨789, true, (67917/500000)⟩, ⟨479, true, (72723/500000)⟩, ⟨589, true, (11367/100000)⟩, ⟨248, true, (54181/500000)⟩, ⟨489, true, (5499/50000)⟩, ⟨26, true, (145951/1000000)⟩, ⟨14, true, (67329/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [22, 49, 10, 6, 102, 42, 68], ⟨126, true, (27657/125000)⟩⟩, ⟨.polynomial 71, [27, 89, 97, 33, 107, 45, 32], ⟨26, true, (38747/250000)⟩⟩, ⟨.polynomial 20, [78, 99, 95, 54, 51, 85, 60], ⟨267, true, (641/4000)⟩⟩, ⟨.polynomial 61, [101, 39, 17, 99, 23, 85, 66], ⟨346, true, (25899/250000)⟩⟩, ⟨.polynomial 21, [111, 87, 27, 21, 51, 31, 65], ⟨47, true, (22377/100000)⟩⟩, ⟨.polynomial 72, [31, 84, 100, 109, 14, 32, 77], ⟨257, true, (134433/1000000)⟩⟩, ⟨.polynomial 23, [111, 17, 11, 41, 30, 84, 74], ⟨146, true, (164681/1000000)⟩⟩, ⟨.polynomial 73, [33, 84, 102, 41, 16, 90, 79], ⟨127, true, (75007/500000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (75007/500000)⟩, ⟨146, true, (164681/1000000)⟩, ⟨257, true, (134433/1000000)⟩, ⟨47, true, (22377/100000)⟩, ⟨346, true, (25899/250000)⟩, ⟨267, true, (641/4000)⟩, ⟨26, true, (38747/250000)⟩, ⟨126, true, (27657/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [113, 85, 13, 42, 107, 91, 80], ⟨178, true, (3873/31250)⟩⟩, ⟨.polynomial 62, [21, 52, 66, 91, 25, 87, 55], ⟨689, true, (81417/500000)⟩⟩, ⟨.polynomial 27, [8, 116, 106], ⟨24, true, (85247/250000)⟩⟩, ⟨.polynomial 63, [11, 117, 7], ⟨34, true, (3371/10000)⟩⟩, ⟨.polynomial 28, [7, 112, 14], ⟨49, true, (57777/125000)⟩⟩, ⟨.polynomial 74, [109, 12, 6], ⟨124, true, (478937/1000000)⟩⟩, ⟨.polynomial 75, [8, 107, 93], ⟨259, true, (320433/1000000)⟩⟩, ⟨.polynomial 66, [12, 57, 43], ⟨278, true, (378583/1000000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (378583/1000000)⟩, ⟨259, true, (320433/1000000)⟩, ⟨124, true, (478937/1000000)⟩, ⟨49, true, (57777/125000)⟩, ⟨34, true, (3371/10000)⟩, ⟨24, true, (85247/250000)⟩, ⟨689, true, (81417/500000)⟩, ⟨178, true, (3873/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨278, true, (378583/1000000)⟩, ⟨259, true, (320433/1000000)⟩, ⟨124, true, (478937/1000000)⟩, ⟨49, true, (57777/125000)⟩, ⟨34, true, (3371/10000)⟩, ⟨24, true, (85247/250000)⟩, ⟨689, true, (81417/500000)⟩, ⟨178, true, (3873/31250)⟩, ⟨127, true, (75007/500000)⟩, ⟨146, true, (164681/1000000)⟩, ⟨346, true, (25899/250000)⟩, ⟨267, true, (641/4000)⟩, ⟨26, true, (38747/250000)⟩, ⟨126, true, (27657/125000)⟩, ⟨789, true, (67917/500000)⟩, ⟨479, true, (72723/500000)⟩, ⟨589, true, (11367/100000)⟩, ⟨248, true, (54181/500000)⟩, ⟨489, true, (5499/50000)⟩, ⟨14, true, (67329/250000)⟩, ⟨148, true, (33833/200000)⟩, ⟨169, true, (57939/200000)⟩, ⟨145, true, (166769/500000)⟩, ⟨378, true, (16011/50000)⟩, ⟨269, false, (576057/1000000)⟩, ⟨245, true, (336907/1000000)⟩, ⟨239, true, (20173/50000)⟩, ⟨69, true, (346511/1000000)⟩, ⟨18, true, (1917/5000)⟩, ⟨15, true, (12291/40000)⟩, ⟨39, true, (264701/500000)⟩, ⟨457, true, (73769/500000)⟩, ⟨678, true, (25549/250000)⟩, ⟨78, true, (37011/100000)⟩, ⟨247, false, (318709/500000)⟩, ⟨17, true, (4851/40000)⟩, ⟨469, true, (206917/1000000)⟩, ⟨467, true, (133753/1000000)⟩, ⟨278, false, (645157/1000000)⟩, ⟨139, true, (171861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨59, false, (2032376439/3125000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 27, 29, 31, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 49, 50, 52, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 32, [11, 75, 58], ⟨269, true, (277/800)⟩⟩, ⟨.polynomial 35, [66, 16, 60], ⟨149, true, (165723/500000)⟩⟩, ⟨.polynomial 67, [23, 26], ⟨129, true, (63283/500000)⟩⟩, ⟨.polynomial 36, [32], ⟨13, true, (12291/40000)⟩⟩, ⟨.polynomial 37, [26], ⟨134, false, (333231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [62, 83, 91, 17, 40, 13, 70], ⟨167, true, (20991/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 69, 41, 90, 91, 73, 26], ⟨478, true, (130489/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [58, 68, 88, 91, 12, 32, 84], ⟨247, true, (194277/500000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (194277/500000)⟩, ⟨478, true, (130489/1000000)⟩, ⟨167, true, (20991/200000)⟩, ⟨134, false, (333231/500000)⟩, ⟨13, true, (12291/40000)⟩, ⟨129, true, (63283/500000)⟩, ⟨149, true, (165723/500000)⟩, ⟨269, true, (277/800)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 14, 35, 90, 97, 87, 34], ⟨236, true, (126001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [59, 23, 90, 42, 98, 88, 35], ⟨237, true, (44867/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 19, 23, 88, 56, 50], ⟨169, false, (19637/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 48, 22, 89, 90, 83, 34], ⟨368, true, (126151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [60, 48, 11, 90, 29, 86], ⟨268, true, (3641/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 73, 0, 26, 38, 35, 80], ⟨456, true, (76891/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [61, 74, 1, 27, 6, 79, 7], ⟨467, true, (135889/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [39, 73, 90, 26, 89, 21], ⟨789, true, (138329/1000000)⟩⟩]
def state24 : List Endpoint := [⟨789, true, (138329/1000000)⟩, ⟨467, true, (135889/1000000)⟩, ⟨456, true, (76891/500000)⟩, ⟨268, true, (3641/31250)⟩, ⟨368, true, (126151/1000000)⟩, ⟨169, false, (19637/40000)⟩, ⟨237, true, (44867/200000)⟩, ⟨236, true, (126001/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [54, 48, 3, 27, 93, 31, 34], ⟨469, true, (3264/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [62, 23, 16, 4, 105, 45, 100], ⟨16, true, (207787/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 2, 93, 18, 106, 46, 101], ⟨17, true, (123831/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [64, 3, 94, 19, 36, 67], ⟨247, false, (633141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 83, 85, 51, 64, 15], ⟨347, false, (524987/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [61, 80, 36, 86, 25, 17, 51], ⟨37, true, (349883/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 81, 37, 87, 108, 4, 49], ⟨67, true, (166231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [63, 82, 38, 88, 108, 51, 103], ⟨78, true, (188397/500000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (188397/500000)⟩, ⟨67, true, (166231/1000000)⟩, ⟨37, true, (349883/1000000)⟩, ⟨347, false, (524987/1000000)⟩, ⟨247, false, (633141/1000000)⟩, ⟨17, true, (123831/1000000)⟩, ⟨16, true, (207787/1000000)⟩, ⟨469, true, (3264/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [64, 83, 39, 89, 88, 84, 30], ⟨678, true, (104809/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 83, 84, 19, 47, 11, 91], ⟨457, true, (150081/1000000)⟩⟩, ⟨.polynomial 41, [110, 7, 89], ⟨15, true, (309831/1000000)⟩⟩, ⟨.polynomial 42, [9, 109, 87], ⟨18, true, (393787/1000000)⟩⟩, ⟨.polynomial 43, [5, 109, 86], ⟨69, true, (352231/1000000)⟩⟩, ⟨.polynomial 68, [19, 104, 97], ⟨239, true, (82067/200000)⟩⟩, ⟨.polynomial 44, [108, 106, 16], ⟨245, true, (169891/500000)⟩⟩, ⟨.polynomial 45, [79, 109, 14], ⟨269, false, (287039/500000)⟩⟩]
def state26 : List Endpoint := [⟨269, false, (287039/500000)⟩, ⟨245, true, (169891/500000)⟩, ⟨239, true, (82067/200000)⟩, ⟨69, true, (352231/1000000)⟩, ⟨18, true, (393787/1000000)⟩, ⟨15, true, (309831/1000000)⟩, ⟨457, true, (150081/1000000)⟩, ⟨678, true, (104809/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨269, false, (287039/500000)⟩, ⟨245, true, (169891/500000)⟩, ⟨239, true, (82067/200000)⟩, ⟨69, true, (352231/1000000)⟩, ⟨18, true, (393787/1000000)⟩, ⟨15, true, (309831/1000000)⟩, ⟨457, true, (150081/1000000)⟩, ⟨678, true, (104809/1000000)⟩, ⟨78, true, (188397/500000)⟩, ⟨67, true, (166231/1000000)⟩, ⟨37, true, (349883/1000000)⟩, ⟨347, false, (524987/1000000)⟩, ⟨247, false, (633141/1000000)⟩, ⟨17, true, (123831/1000000)⟩, ⟨16, true, (207787/1000000)⟩, ⟨469, true, (3264/15625)⟩, ⟨789, true, (138329/1000000)⟩, ⟨467, true, (135889/1000000)⟩, ⟨268, true, (3641/31250)⟩, ⟨368, true, (126151/1000000)⟩, ⟨237, true, (44867/200000)⟩, ⟨236, true, (126001/1000000)⟩, ⟨478, true, (130489/1000000)⟩, ⟨167, true, (20991/200000)⟩, ⟨134, false, (333231/500000)⟩, ⟨13, true, (12291/40000)⟩, ⟨129, true, (63283/500000)⟩, ⟨149, true, (165723/500000)⟩, ⟨269, true, (277/800)⟩, ⟨259, true, (320433/1000000)⟩, ⟨124, true, (478937/1000000)⟩, ⟨49, true, (57777/125000)⟩, ⟨24, true, (85247/250000)⟩, ⟨689, true, (81417/500000)⟩, ⟨178, true, (3873/31250)⟩, ⟨146, true, (164681/1000000)⟩, ⟨346, true, (25899/250000)⟩, ⟨267, true, (641/4000)⟩, ⟨26, true, (38747/250000)⟩, ⟨589, true, (11367/100000)⟩, ⟨14, true, (67329/250000)⟩, ⟨139, true, (171861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 48, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [36, 71, 17], ⟨347, true, (66497/200000)⟩⟩, ⟨.polynomial 47, [37, 71, 16], ⟨349, true, (101373/250000)⟩⟩, ⟨.polynomial 48, [73, 21, 9], ⟨378, true, (8099/25000)⟩⟩, ⟨.polynomial 49, [22, 73, 36], ⟨389, true, (76397/200000)⟩⟩, ⟨.polynomial 50, [10, 70, 68], ⟨145, true, (336081/1000000)⟩⟩, ⟨.polynomial 51, [28, 65, 64], ⟨169, true, (58191/200000)⟩⟩, ⟨.polynomial 52, [40, 66, 22], ⟨189, true, (71053/200000)⟩⟩, ⟨.polynomial 4, [39, 33, 95, 85, 58], ⟨29, true, (123953/1000000)⟩⟩]
def state27 : List Endpoint := [⟨29, true, (123953/1000000)⟩, ⟨189, true, (71053/200000)⟩, ⟨169, true, (58191/200000)⟩, ⟨145, true, (336081/1000000)⟩, ⟨389, true, (76397/200000)⟩, ⟨378, true, (8099/25000)⟩, ⟨349, true, (101373/250000)⟩, ⟨347, true, (66497/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 69, [48, 76, 93, 3, 64], ⟨148, true, (5381/31250)⟩⟩, ⟨.polynomial 53, [34, 4, 14, 83, 54], ⟨14, true, (54683/200000)⟩⟩, ⟨.polynomial 55, [95, 49, 91, 78, 63], ⟨489, true, (5501/50000)⟩⟩, ⟨.polynomial 10, [91, 0, 86, 84, 55], ⟨248, true, (108367/1000000)⟩⟩, ⟨.polynomial 76, [4, 28, 93, 88, 59], ⟨79, true, (46627/500000)⟩⟩, ⟨.polynomial 77, [42, 2, 88, 80, 63], ⟨589, true, (4557/40000)⟩⟩, ⟨.polynomial 56, [92, 73, 90, 29, 14], ⟨479, true, (36567/250000)⟩⟩, ⟨.polynomial 57, [91, 48, 90, 74, 15], ⟨789, true, (69403/500000)⟩⟩]
def state28 : List Endpoint := [⟨789, true, (69403/500000)⟩, ⟨479, true, (36567/250000)⟩, ⟨589, true, (4557/40000)⟩, ⟨79, true, (46627/500000)⟩, ⟨248, true, (108367/1000000)⟩, ⟨489, true, (5501/50000)⟩, ⟨14, true, (54683/200000)⟩, ⟨148, true, (5381/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [96, 19, 12, 54, 18, 98, 63], ⟨36, true, (29709/200000)⟩⟩, ⟨.polynomial 59, [21, 45, 10, 55, 100, 35, 69], ⟨126, true, (115583/500000)⟩⟩, ⟨.polynomial 78, [40, 39, 15, 97, 91, 55, 29], ⟨268, true, (58547/500000)⟩⟩, ⟨.polynomial 71, [51, 90, 98, 29, 105, 39, 30], ⟨26, true, (81063/500000)⟩⟩, ⟨.polynomial 20, [79, 50, 96, 55, 48, 86, 62], ⟨267, true, (837/5000)⟩⟩, ⟨.polynomial 61, [101, 36, 17, 100, 23, 86, 68], ⟨346, true, (13287/125000)⟩⟩, ⟨.polynomial 21, [109, 88, 27, 21, 47, 28, 67], ⟨47, true, (228857/1000000)⟩⟩, ⟨.polynomial 72, [55, 85, 101, 107, 15, 29, 78], ⟨257, true, (137103/1000000)⟩⟩]
def state29 : List Endpoint := [⟨257, true, (137103/1000000)⟩, ⟨47, true, (228857/1000000)⟩, ⟨346, true, (13287/125000)⟩, ⟨267, true, (837/5000)⟩, ⟨26, true, (81063/500000)⟩, ⟨268, true, (58547/500000)⟩, ⟨126, true, (115583/500000)⟩, ⟨36, true, (29709/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [109, 18, 13, 38, 55, 85, 76], ⟨146, true, (168047/1000000)⟩⟩, ⟨.polynomial 73, [57, 85, 103, 38, 17, 91, 80], ⟨127, true, (77099/500000)⟩⟩, ⟨.polynomial 24, [111, 86, 15, 39, 107, 92, 81], ⟨178, true, (62139/500000)⟩⟩, ⟨.polynomial 62, [54, 46, 68, 92, 25, 88, 51], ⟨689, true, (33457/200000)⟩⟩, ⟨.polynomial 27, [8, 114, 107], ⟨24, true, (174063/500000)⟩⟩, ⟨.polynomial 63, [12, 115, 7], ⟨34, true, (347841/1000000)⟩⟩, ⟨.polynomial 79, [40, 17, 99], ⟨39, true, (536137/1000000)⟩⟩, ⟨.polynomial 30, [40, 18, 90], ⟨69, true, (70497/200000)⟩⟩]
def state30 : List Endpoint := [⟨69, true, (70497/200000)⟩, ⟨39, true, (536137/1000000)⟩, ⟨34, true, (347841/1000000)⟩, ⟨24, true, (174063/500000)⟩, ⟨689, true, (33457/200000)⟩, ⟨178, true, (62139/500000)⟩, ⟨127, true, (77099/500000)⟩, ⟨146, true, (168047/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨69, true, (70497/200000)⟩, ⟨39, true, (536137/1000000)⟩, ⟨34, true, (347841/1000000)⟩, ⟨24, true, (174063/500000)⟩, ⟨689, true, (33457/200000)⟩, ⟨178, true, (62139/500000)⟩, ⟨127, true, (77099/500000)⟩, ⟨146, true, (168047/1000000)⟩, ⟨257, true, (137103/1000000)⟩, ⟨47, true, (228857/1000000)⟩, ⟨346, true, (13287/125000)⟩, ⟨267, true, (837/5000)⟩, ⟨26, true, (81063/500000)⟩, ⟨268, true, (58547/500000)⟩, ⟨126, true, (115583/500000)⟩, ⟨789, true, (69403/500000)⟩, ⟨479, true, (36567/250000)⟩, ⟨589, true, (4557/40000)⟩, ⟨79, true, (46627/500000)⟩, ⟨248, true, (108367/1000000)⟩, ⟨489, true, (5501/50000)⟩, ⟨14, true, (54683/200000)⟩, ⟨148, true, (5381/31250)⟩, ⟨29, true, (123953/1000000)⟩, ⟨169, true, (58191/200000)⟩, ⟨145, true, (336081/1000000)⟩, ⟨378, true, (8099/25000)⟩, ⟨269, false, (287039/500000)⟩, ⟨245, true, (169891/500000)⟩, ⟨239, true, (82067/200000)⟩, ⟨18, true, (393787/1000000)⟩, ⟨15, true, (309831/1000000)⟩, ⟨457, true, (150081/1000000)⟩, ⟨678, true, (104809/1000000)⟩, ⟨78, true, (188397/500000)⟩, ⟨247, false, (633141/1000000)⟩, ⟨17, true, (123831/1000000)⟩, ⟨469, true, (3264/15625)⟩, ⟨467, true, (135889/1000000)⟩, ⟨139, true, (171861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 36, 37, 38, 39, 40, 44, 45, 47, 49, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 74, [77, 14, 7], ⟨124, true, (492213/1000000)⟩⟩, ⟨.polynomial 64, [78, 12, 39], ⟨247, true, (396289/1000000)⟩⟩, ⟨.polynomial 75, [10, 76, 62], ⟨259, true, (323103/1000000)⟩⟩, ⟨.polynomial 66, [14, 16, 36], ⟨278, true, (389303/1000000)⟩⟩, ⟨.polynomial 32, [15, 78, 61], ⟨269, true, (1767/5000)⟩⟩, ⟨.polynomial 80, [79, 50, 20], ⟨278, false, (80521/125000)⟩⟩, ⟨.polynomial 35, [70, 22, 64], ⟨149, true, (83067/250000)⟩⟩, ⟨.polynomial 67, [31, 34], ⟨129, true, (127679/1000000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (127679/1000000)⟩, ⟨149, true, (83067/250000)⟩, ⟨278, false, (80521/125000)⟩, ⟨269, true, (1767/5000)⟩, ⟨278, true, (389303/1000000)⟩, ⟨259, true, (323103/1000000)⟩, ⟨247, true, (396289/1000000)⟩, ⟨124, true, (492213/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [39], ⟨13, true, (309831/1000000)⟩⟩, ⟨.polynomial 37, [34], ⟨134, false, (663919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 87, 94, 22, 46, 16, 74], ⟨167, true, (1059/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 73, 47, 93, 94, 77, 33], ⟨478, true, (65461/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 16, 12, 92, 99, 90, 41], ⟨236, true, (31683/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 28, 31, 47, 100, 91, 42], ⟨237, true, (57417/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [63, 21, 28, 91, 60, 54], ⟨169, false, (245461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 53, 26, 92, 93, 86, 41], ⟨368, true, (31731/250000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (31731/250000)⟩, ⟨169, false, (245461/500000)⟩, ⟨237, true, (57417/250000)⟩, ⟨236, true, (31683/250000)⟩, ⟨478, true, (65461/500000)⟩, ⟨167, true, (1059/10000)⟩, ⟨134, false, (663919/1000000)⟩, ⟨13, true, (309831/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 53, 11, 93, 35, 89], ⟨268, true, (117399/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [64, 76, 0, 31, 45, 42, 83], ⟨456, true, (38679/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 77, 1, 32, 16, 82, 6], ⟨467, true, (34329/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [46, 76, 93, 30, 92, 23], ⟨789, true, (139527/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [14, 53, 3, 31, 96, 36, 40], ⟨469, true, (105821/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 25, 16, 4, 107, 51, 102], ⟨16, true, (53587/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [67, 2, 96, 18, 108, 52, 103], ⟨17, true, (124933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [68, 3, 97, 19, 46, 102], ⟨79, true, (93423/1000000)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (93423/1000000)⟩, ⟨17, true, (124933/1000000)⟩, ⟨16, true, (53587/250000)⟩, ⟨469, true, (105821/500000)⟩, ⟨789, true, (139527/1000000)⟩, ⟨467, true, (34329/250000)⟩, ⟨456, true, (38679/250000)⟩, ⟨268, true, (117399/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [69, 4, 98, 20, 43, 72], ⟨247, false, (315971/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 87, 89, 57, 69, 15], ⟨347, false, (523277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [66, 84, 42, 90, 28, 17, 27], ⟨37, true, (35453/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 85, 43, 91, 111, 5, 27], ⟨67, true, (84579/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 86, 44, 92, 111, 58, 107], ⟨78, true, (5933/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 87, 45, 93, 92, 88, 33], ⟨678, true, (52781/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 87, 88, 19, 55, 12, 95], ⟨457, true, (7537/50000)⟩⟩, ⟨.polynomial 0, [4, 7, 98], ⟨39, true, (540953/1000000)⟩⟩]
def state34 : List Endpoint := [⟨39, true, (540953/1000000)⟩, ⟨457, true, (7537/50000)⟩, ⟨678, true, (52781/500000)⟩, ⟨78, true, (5933/15625)⟩, ⟨67, true, (84579/500000)⟩, ⟨37, true, (35453/100000)⟩, ⟨347, false, (523277/1000000)⟩, ⟨247, false, (315971/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [41, 8, 48], ⟨49, true, (117137/250000)⟩⟩, ⟨.polynomial 41, [115, 10, 95], ⟨15, true, (310933/1000000)⟩⟩, ⟨.polynomial 42, [12, 114, 93], ⟨18, true, (100087/250000)⟩⟩, ⟨.polynomial 43, [7, 11, 92], ⟨69, true, (355581/1000000)⟩⟩, ⟨.polynomial 68, [22, 110, 103], ⟨239, true, (103917/250000)⟩⟩, ⟨.polynomial 44, [114, 112, 19], ⟨245, true, (85179/250000)⟩⟩, ⟨.polynomial 45, [86, 115, 17], ⟨269, false, (142833/250000)⟩⟩, ⟨.polynomial 46, [49, 108, 20], ⟨347, true, (84153/250000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (84153/250000)⟩, ⟨269, false, (142833/250000)⟩, ⟨245, true, (85179/250000)⟩, ⟨239, true, (103917/250000)⟩, ⟨69, true, (355581/1000000)⟩, ⟨18, true, (100087/250000)⟩, ⟨15, true, (310933/1000000)⟩, ⟨49, true, (117137/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨347, true, (84153/250000)⟩, ⟨269, false, (142833/250000)⟩, ⟨245, true, (85179/250000)⟩, ⟨239, true, (103917/250000)⟩, ⟨69, true, (355581/1000000)⟩, ⟨18, true, (100087/250000)⟩, ⟨15, true, (310933/1000000)⟩, ⟨49, true, (117137/250000)⟩, ⟨39, true, (540953/1000000)⟩, ⟨457, true, (7537/50000)⟩, ⟨678, true, (52781/500000)⟩, ⟨78, true, (5933/15625)⟩, ⟨67, true, (84579/500000)⟩, ⟨37, true, (35453/100000)⟩, ⟨347, false, (523277/1000000)⟩, ⟨247, false, (315971/500000)⟩, ⟨17, true, (124933/1000000)⟩, ⟨16, true, (53587/250000)⟩, ⟨469, true, (105821/500000)⟩, ⟨789, true, (139527/1000000)⟩, ⟨467, true, (34329/250000)⟩, ⟨268, true, (117399/1000000)⟩, ⟨368, true, (31731/250000)⟩, ⟨237, true, (57417/250000)⟩, ⟨236, true, (31683/250000)⟩, ⟨478, true, (65461/500000)⟩, ⟨167, true, (1059/10000)⟩, ⟨134, false, (663919/1000000)⟩, ⟨13, true, (309831/1000000)⟩, ⟨129, true, (127679/1000000)⟩, ⟨149, true, (83067/250000)⟩, ⟨269, true, (1767/5000)⟩, ⟨259, true, (323103/1000000)⟩, ⟨124, true, (492213/1000000)⟩, ⟨34, true, (347841/1000000)⟩, ⟨24, true, (174063/500000)⟩, ⟨689, true, (33457/200000)⟩, ⟨178, true, (62139/500000)⟩, ⟨146, true, (168047/1000000)⟩, ⟨346, true, (13287/125000)⟩, ⟨267, true, (837/5000)⟩, ⟨26, true, (81063/500000)⟩, ⟨589, true, (4557/40000)⟩, ⟨14, true, (54683/200000)⟩, ⟨139, true, (171861/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 42, 43, 44, 45, 47, 50, 51, 52, 57, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [39, 73, 18], ⟨349, true, (205469/500000)⟩⟩, ⟨.polynomial 48, [75, 23, 11], ⟨378, true, (162743/500000)⟩⟩, ⟨.polynomial 49, [24, 75, 38], ⟨389, true, (387209/1000000)⟩⟩, ⟨.polynomial 50, [12, 72, 70], ⟨145, true, (16837/50000)⟩⟩, ⟨.polynomial 51, [30, 67, 66], ⟨169, true, (2919/10000)⟩⟩, ⟨.polynomial 52, [42, 68, 24], ⟨189, true, (71361/200000)⟩⟩, ⟨.polynomial 4, [41, 35, 97, 87, 60], ⟨29, true, (62719/500000)⟩⟩, ⟨.polynomial 69, [50, 78, 95, 3, 66], ⟨148, true, (173011/1000000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (173011/1000000)⟩, ⟨29, true, (62719/500000)⟩, ⟨189, true, (71361/200000)⟩, ⟨169, true, (2919/10000)⟩, ⟨145, true, (16837/50000)⟩, ⟨389, true, (387209/1000000)⟩, ⟨378, true, (162743/500000)⟩, ⟨349, true, (205469/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 53, [36, 4, 14, 85, 56], ⟨14, true, (27519/100000)⟩⟩, ⟨.polynomial 55, [97, 51, 93, 80, 65], ⟨489, true, (110101/1000000)⟩⟩, ⟨.polynomial 10, [93, 0, 88, 86, 57], ⟨248, true, (54189/500000)⟩⟩, ⟨.polynomial 76, [4, 30, 95, 90, 61], ⟨79, true, (4683/50000)⟩⟩, ⟨.polynomial 77, [44, 2, 90, 82, 65], ⟨589, true, (114291/1000000)⟩⟩, ⟨.polynomial 56, [94, 75, 92, 31, 14], ⟨479, true, (73709/500000)⟩⟩, ⟨.polynomial 57, [93, 50, 92, 76, 15], ⟨789, true, (140197/1000000)⟩⟩, ⟨.polynomial 70, [98, 19, 12, 56, 18, 100, 65], ⟨36, true, (76773/500000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (76773/500000)⟩, ⟨789, true, (140197/1000000)⟩, ⟨479, true, (73709/500000)⟩, ⟨589, true, (114291/1000000)⟩, ⟨79, true, (4683/50000)⟩, ⟨248, true, (54189/500000)⟩, ⟨489, true, (110101/1000000)⟩, ⟨14, true, (27519/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [21, 47, 10, 57, 102, 37, 71], ⟨126, true, (240313/1000000)⟩⟩, ⟨.polynomial 78, [42, 41, 15, 99, 93, 57, 31], ⟨268, true, (59653/500000)⟩⟩, ⟨.polynomial 71, [53, 92, 100, 31, 107, 41, 32], ⟨26, true, (82849/500000)⟩⟩, ⟨.polynomial 20, [81, 52, 98, 57, 50, 88, 64], ⟨267, true, (171423/1000000)⟩⟩, ⟨.polynomial 61, [103, 38, 17, 102, 23, 88, 70], ⟨346, true, (26927/250000)⟩⟩, ⟨.polynomial 21, [111, 90, 27, 21, 49, 30, 69], ⟨47, true, (57859/250000)⟩⟩, ⟨.polynomial 72, [57, 87, 103, 109, 15, 31, 80], ⟨257, true, (6913/50000)⟩⟩, ⟨.polynomial 23, [111, 18, 13, 40, 30, 87, 78], ⟨146, true, (84933/500000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (84933/500000)⟩, ⟨257, true, (6913/50000)⟩, ⟨47, true, (57859/250000)⟩, ⟨346, true, (26927/250000)⟩, ⟨267, true, (171423/1000000)⟩, ⟨26, true, (82849/500000)⟩, ⟨268, true, (59653/500000)⟩, ⟨126, true, (240313/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [59, 87, 105, 40, 17, 93, 82], ⟨127, true, (39017/250000)⟩⟩, ⟨.polynomial 81, [59, 88, 24, 41, 33, 94, 83], ⟨137, true, (159951/1000000)⟩⟩, ⟨.polynomial 24, [114, 89, 16, 42, 110, 95, 84], ⟨178, true, (24887/200000)⟩⟩, ⟨.polynomial 62, [57, 49, 71, 95, 26, 91, 54], ⟨689, true, (169231/1000000)⟩⟩, ⟨.polynomial 27, [9, 117, 110], ⟨24, true, (175849/500000)⟩⟩, ⟨.polynomial 63, [13, 118, 8], ⟨34, true, (177127/500000)⟩⟩, ⟨.polynomial 79, [43, 18, 102], ⟨39, true, (54119/100000)⟩⟩, ⟨.polynomial 30, [43, 19, 93], ⟨69, true, (177909/500000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (177909/500000)⟩, ⟨39, true, (54119/100000)⟩, ⟨34, true, (177127/500000)⟩, ⟨24, true, (175849/500000)⟩, ⟨689, true, (169231/1000000)⟩, ⟨178, true, (24887/200000)⟩, ⟨137, true, (159951/1000000)⟩, ⟨127, true, (39017/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨69, true, (177909/500000)⟩, ⟨39, true, (54119/100000)⟩, ⟨34, true, (177127/500000)⟩, ⟨24, true, (175849/500000)⟩, ⟨689, true, (169231/1000000)⟩, ⟨178, true, (24887/200000)⟩, ⟨137, true, (159951/1000000)⟩, ⟨127, true, (39017/250000)⟩, ⟨146, true, (84933/500000)⟩, ⟨257, true, (6913/50000)⟩, ⟨47, true, (57859/250000)⟩, ⟨346, true, (26927/250000)⟩, ⟨267, true, (171423/1000000)⟩, ⟨26, true, (82849/500000)⟩, ⟨268, true, (59653/500000)⟩, ⟨126, true, (240313/1000000)⟩, ⟨789, true, (140197/1000000)⟩, ⟨479, true, (73709/500000)⟩, ⟨589, true, (114291/1000000)⟩, ⟨79, true, (4683/50000)⟩, ⟨248, true, (54189/500000)⟩, ⟨489, true, (110101/1000000)⟩, ⟨14, true, (27519/100000)⟩, ⟨148, true, (173011/1000000)⟩, ⟨29, true, (62719/500000)⟩, ⟨169, true, (2919/10000)⟩, ⟨145, true, (16837/50000)⟩, ⟨378, true, (162743/500000)⟩, ⟨269, false, (142833/250000)⟩, ⟨245, true, (85179/250000)⟩, ⟨239, true, (103917/250000)⟩, ⟨18, true, (100087/250000)⟩, ⟨15, true, (310933/1000000)⟩, ⟨457, true, (7537/50000)⟩, ⟨678, true, (52781/500000)⟩, ⟨78, true, (5933/15625)⟩, ⟨247, false, (315971/500000)⟩, ⟨17, true, (124933/1000000)⟩, ⟨467, true, (34329/250000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 33, 34, 35, 37, 38, 41, 42, 43, 47, 48, 52, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 74, [76, 15, 8], ⟨124, true, (503179/1000000)⟩⟩, ⟨.polynomial 64, [77, 13, 39], ⟨247, true, (401739/1000000)⟩⟩, ⟨.polynomial 75, [11, 75, 61], ⟨259, true, (16213/50000)⟩⟩, ⟨.polynomial 66, [15, 17, 37], ⟨278, true, (396291/1000000)⟩⟩, ⟨.polynomial 32, [16, 77, 60], ⟨269, true, (357423/1000000)⟩⟩, ⟨.polynomial 80, [78, 49, 21], ⟨278, false, (642777/1000000)⟩⟩, ⟨.polynomial 33, [12, 72, 63], ⟨139, true, (345951/1000000)⟩⟩, ⟨.polynomial 35, [70, 24, 64], ⟨149, true, (166709/500000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (166709/500000)⟩, ⟨139, true, (345951/1000000)⟩, ⟨278, false, (642777/1000000)⟩, ⟨269, true, (357423/1000000)⟩, ⟨278, true, (396291/1000000)⟩, ⟨259, true, (16213/50000)⟩, ⟨247, true, (401739/1000000)⟩, ⟨124, true, (503179/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 67, [33, 36], ⟨129, true, (128877/1000000)⟩⟩, ⟨.polynomial 36, [41], ⟨13, true, (310933/1000000)⟩⟩, ⟨.polynomial 37, [36], ⟨134, false, (33163/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 87, 94, 24, 48, 18, 74], ⟨167, true, (106317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 73, 49, 93, 94, 77, 35], ⟨478, true, (131039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 17, 13, 92, 99, 90, 43], ⟨236, true, (127299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 30, 33, 49, 100, 91, 44], ⟨237, true, (233041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [63, 23, 30, 91, 60, 54], ⟨169, false, (12273/25000)⟩⟩]
def state41 : List Endpoint := [⟨169, false, (12273/25000)⟩, ⟨237, true, (233041/1000000)⟩, ⟨236, true, (127299/1000000)⟩, ⟨478, true, (131039/1000000)⟩, ⟨167, true, (106317/1000000)⟩, ⟨134, false, (33163/50000)⟩, ⟨13, true, (310933/1000000)⟩, ⟨129, true, (128877/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 54, 28, 92, 93, 86, 43], ⟨368, true, (127213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 75, 31, 32, 46, 43, 82], ⟨456, true, (15547/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 76, 32, 33, 16, 81, 5], ⟨467, true, (138373/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [47, 75, 92, 31, 91, 23], ⟨789, true, (70257/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [14, 54, 34, 32, 95, 37, 41], ⟨469, true, (212919/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 25, 16, 35, 106, 52, 101], ⟨16, true, (109203/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [66, 2, 95, 18, 107, 53, 102], ⟨17, true, (12563/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [67, 3, 96, 19, 47, 101], ⟨79, true, (93801/1000000)⟩⟩]
def state42 : List Endpoint := [⟨79, true, (93801/1000000)⟩, ⟨17, true, (12563/100000)⟩, ⟨16, true, (109203/500000)⟩, ⟨469, true, (212919/1000000)⟩, ⟨789, true, (70257/500000)⟩, ⟨467, true, (138373/1000000)⟩, ⟨456, true, (15547/100000)⟩, ⟨368, true, (127213/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [68, 4, 97, 20, 44, 71], ⟨247, false, (315477/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 86, 88, 58, 68, 14], ⟨347, false, (261417/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [65, 83, 43, 89, 28, 16, 27], ⟨37, true, (178599/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [66, 84, 44, 90, 110, 5, 27], ⟨67, true, (171063/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 85, 45, 91, 110, 59, 106], ⟨78, true, (381711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 86, 46, 92, 91, 87, 33], ⟨678, true, (105891/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 86, 87, 18, 56, 12, 94], ⟨457, true, (4719/31250)⟩⟩, ⟨.polynomial 0, [4, 7, 97], ⟨39, true, (543999/1000000)⟩⟩]
def state43 : List Endpoint := [⟨39, true, (543999/1000000)⟩, ⟨457, true, (4719/31250)⟩, ⟨678, true, (105891/1000000)⟩, ⟨78, true, (381711/1000000)⟩, ⟨67, true, (171063/1000000)⟩, ⟨37, true, (178599/500000)⟩, ⟨347, false, (261417/500000)⟩, ⟨247, false, (315477/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [42, 8, 49], ⟨49, true, (94531/200000)⟩⟩, ⟨.polynomial 41, [114, 10, 94], ⟨15, true, (31163/100000)⟩⟩, ⟨.polynomial 42, [12, 113, 92], ⟨18, true, (202203/500000)⟩⟩, ⟨.polynomial 43, [7, 11, 91], ⟨69, true, (44733/125000)⟩⟩, ⟨.polynomial 68, [21, 109, 102], ⟨239, true, (419041/1000000)⟩⟩, ⟨.polynomial 44, [113, 111, 19], ⟨245, true, (34147/100000)⟩⟩, ⟨.polynomial 45, [85, 114, 17], ⟨269, false, (114011/200000)⟩⟩, ⟨.polynomial 46, [50, 107, 20], ⟨347, true, (339081/1000000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (339081/1000000)⟩, ⟨269, false, (114011/200000)⟩, ⟨245, true, (34147/100000)⟩, ⟨239, true, (419041/1000000)⟩, ⟨69, true, (44733/125000)⟩, ⟨18, true, (202203/500000)⟩, ⟨15, true, (31163/100000)⟩, ⟨49, true, (94531/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨347, true, (339081/1000000)⟩, ⟨269, false, (114011/200000)⟩, ⟨245, true, (34147/100000)⟩, ⟨239, true, (419041/1000000)⟩, ⟨69, true, (44733/125000)⟩, ⟨18, true, (202203/500000)⟩, ⟨15, true, (31163/100000)⟩, ⟨49, true, (94531/200000)⟩, ⟨39, true, (543999/1000000)⟩, ⟨457, true, (4719/31250)⟩, ⟨678, true, (105891/1000000)⟩, ⟨78, true, (381711/1000000)⟩, ⟨67, true, (171063/1000000)⟩, ⟨37, true, (178599/500000)⟩, ⟨347, false, (261417/500000)⟩, ⟨247, false, (315477/500000)⟩, ⟨17, true, (12563/100000)⟩, ⟨16, true, (109203/500000)⟩, ⟨469, true, (212919/1000000)⟩, ⟨789, true, (70257/500000)⟩, ⟨467, true, (138373/1000000)⟩, ⟨368, true, (127213/1000000)⟩, ⟨237, true, (233041/1000000)⟩, ⟨236, true, (127299/1000000)⟩, ⟨478, true, (131039/1000000)⟩, ⟨167, true, (106317/1000000)⟩, ⟨134, false, (33163/50000)⟩, ⟨13, true, (310933/1000000)⟩, ⟨129, true, (128877/1000000)⟩, ⟨149, true, (166709/500000)⟩, ⟨139, true, (345951/1000000)⟩, ⟨269, true, (357423/1000000)⟩, ⟨259, true, (16213/50000)⟩, ⟨124, true, (503179/1000000)⟩, ⟨34, true, (177127/500000)⟩, ⟨24, true, (175849/500000)⟩, ⟨689, true, (169231/1000000)⟩, ⟨178, true, (24887/200000)⟩, ⟨146, true, (84933/500000)⟩, ⟨346, true, (26927/250000)⟩, ⟨267, true, (171423/1000000)⟩, ⟨26, true, (82849/500000)⟩, ⟨268, true, (59653/500000)⟩, ⟨589, true, (114291/1000000)⟩, ⟨14, true, (27519/100000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 42, 43, 44, 45, 48, 51, 52, 53, 54, 58, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [39, 73, 18], ⟨349, true, (413627/1000000)⟩⟩, ⟨.polynomial 48, [75, 22, 11], ⟨378, true, (40763/125000)⟩⟩, ⟨.polynomial 49, [23, 75, 38], ⟨389, true, (97361/250000)⟩⟩, ⟨.polynomial 50, [12, 72, 70], ⟨145, true, (21063/62500)⟩⟩, ⟨.polynomial 51, [29, 67, 66], ⟨169, true, (292317/1000000)⟩⟩, ⟨.polynomial 52, [42, 68, 24], ⟨189, true, (357949/1000000)⟩⟩, ⟨.polynomial 4, [41, 34, 97, 87, 60], ⟨29, true, (7903/62500)⟩⟩, ⟨.polynomial 69, [51, 78, 95, 3, 66], ⟨148, true, (173359/1000000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (173359/1000000)⟩, ⟨29, true, (7903/62500)⟩, ⟨189, true, (357949/1000000)⟩, ⟨169, true, (292317/1000000)⟩, ⟨145, true, (21063/62500)⟩, ⟨389, true, (97361/250000)⟩, ⟨378, true, (40763/125000)⟩, ⟨349, true, (413627/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [35, 4, 14, 85, 56], ⟨14, true, (276061/1000000)⟩⟩, ⟨.polynomial 55, [97, 52, 93, 80, 65], ⟨489, true, (55109/500000)⟩⟩, ⟨.polynomial 10, [93, 0, 88, 86, 57], ⟨248, true, (54197/500000)⟩⟩, ⟨.polynomial 76, [4, 30, 95, 90, 61], ⟨79, true, (93963/1000000)⟩⟩, ⟨.polynomial 77, [44, 2, 90, 82, 65], ⟨589, true, (114479/1000000)⟩⟩, ⟨.polynomial 56, [94, 75, 92, 31, 14], ⟨479, true, (36989/250000)⟩⟩, ⟨.polynomial 57, [93, 50, 92, 76, 15], ⟨789, true, (140829/1000000)⟩⟩, ⟨.polynomial 70, [98, 19, 12, 56, 18, 100, 65], ⟨36, true, (39037/250000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (39037/250000)⟩, ⟨789, true, (140829/1000000)⟩, ⟨479, true, (36989/250000)⟩, ⟨589, true, (114479/1000000)⟩, ⟨79, true, (93963/1000000)⟩, ⟨248, true, (54197/500000)⟩, ⟨489, true, (55109/500000)⟩, ⟨14, true, (276061/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 59, [21, 47, 10, 57, 102, 58, 71], ⟨126, true, (30711/125000)⟩⟩, ⟨.polynomial 78, [41, 40, 15, 99, 93, 57, 31], ⟨268, true, (120403/1000000)⟩⟩, ⟨.polynomial 71, [53, 92, 100, 31, 107, 40, 32], ⟨26, true, (41887/250000)⟩⟩, ⟨.polynomial 20, [81, 52, 98, 57, 50, 88, 64], ⟨267, true, (87133/500000)⟩⟩, ⟨.polynomial 61, [103, 38, 17, 102, 23, 88, 70], ⟨346, true, (108439/1000000)⟩⟩, ⟨.polynomial 21, [111, 90, 27, 21, 48, 30, 69], ⟨47, true, (116441/500000)⟩⟩, ⟨.polynomial 72, [57, 87, 103, 109, 15, 31, 80], ⟨257, true, (138879/1000000)⟩⟩, ⟨.polynomial 23, [111, 18, 13, 40, 30, 87, 78], ⟨146, true, (6839/40000)⟩⟩]
def state47 : List Endpoint := [⟨146, true, (6839/40000)⟩, ⟨257, true, (138879/1000000)⟩, ⟨47, true, (116441/500000)⟩, ⟨346, true, (108439/1000000)⟩, ⟨267, true, (87133/500000)⟩, ⟨26, true, (41887/250000)⟩, ⟨268, true, (120403/1000000)⟩, ⟨126, true, (30711/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [59, 87, 105, 40, 17, 93, 82], ⟨127, true, (78577/500000)⟩⟩, ⟨.polynomial 81, [59, 88, 24, 41, 33, 94, 83], ⟨137, true, (80873/500000)⟩⟩, ⟨.polynomial 24, [114, 89, 16, 42, 110, 95, 84], ⟨178, true, (1946/15625)⟩⟩, ⟨.polynomial 62, [56, 48, 57, 95, 26, 91, 53], ⟨689, true, (85227/500000)⟩⟩, ⟨.polynomial 27, [9, 117, 110], ⟨24, true, (88387/250000)⟩⟩, ⟨.polynomial 63, [13, 118, 8], ⟨34, true, (357587/1000000)⟩⟩, ⟨.polynomial 79, [43, 18, 102], ⟨39, true, (544161/1000000)⟩⟩, ⟨.polynomial 30, [43, 19, 93], ⟨69, true, (179013/500000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (179013/500000)⟩, ⟨39, true, (544161/1000000)⟩, ⟨34, true, (357587/1000000)⟩, ⟨24, true, (88387/250000)⟩, ⟨689, true, (85227/500000)⟩, ⟨178, true, (1946/15625)⟩, ⟨137, true, (80873/500000)⟩, ⟨127, true, (78577/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨69, true, (179013/500000)⟩, ⟨39, true, (544161/1000000)⟩, ⟨34, true, (357587/1000000)⟩, ⟨24, true, (88387/250000)⟩, ⟨689, true, (85227/500000)⟩, ⟨178, true, (1946/15625)⟩, ⟨137, true, (80873/500000)⟩, ⟨127, true, (78577/500000)⟩, ⟨146, true, (6839/40000)⟩, ⟨257, true, (138879/1000000)⟩, ⟨47, true, (116441/500000)⟩, ⟨346, true, (108439/1000000)⟩, ⟨267, true, (87133/500000)⟩, ⟨26, true, (41887/250000)⟩, ⟨268, true, (120403/1000000)⟩, ⟨126, true, (30711/125000)⟩, ⟨789, true, (140829/1000000)⟩, ⟨479, true, (36989/250000)⟩, ⟨589, true, (114479/1000000)⟩, ⟨79, true, (93963/1000000)⟩, ⟨248, true, (54197/500000)⟩, ⟨489, true, (55109/500000)⟩, ⟨14, true, (276061/1000000)⟩, ⟨148, true, (173359/1000000)⟩, ⟨29, true, (7903/62500)⟩, ⟨169, true, (292317/1000000)⟩, ⟨145, true, (21063/62500)⟩, ⟨378, true, (40763/125000)⟩, ⟨269, false, (114011/200000)⟩, ⟨245, true, (34147/100000)⟩, ⟨239, true, (419041/1000000)⟩, ⟨18, true, (202203/500000)⟩, ⟨15, true, (31163/100000)⟩, ⟨457, true, (4719/31250)⟩, ⟨678, true, (105891/1000000)⟩, ⟨78, true, (381711/1000000)⟩, ⟨247, false, (315477/500000)⟩, ⟨17, true, (12563/100000)⟩, ⟨467, true, (138373/1000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 33, 34, 35, 37, 38, 41, 42, 43, 47, 48, 52, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 74, [76, 15, 8], ⟨124, true, (509663/1000000)⟩⟩, ⟨.polynomial 64, [77, 13, 39], ⟨247, true, (405639/1000000)⟩⟩, ⟨.polynomial 75, [11, 75, 61], ⟨259, true, (324879/1000000)⟩⟩, ⟨.polynomial 66, [15, 17, 37], ⟨278, true, (5007/12500)⟩⟩, ⟨.polynomial 32, [16, 77, 60], ⟨269, true, (180133/500000)⟩⟩, ⟨.polynomial 80, [78, 49, 21], ⟨278, false, (128429/200000)⟩⟩, ⟨.polynomial 33, [12, 72, 63], ⟨139, true, (173873/500000)⟩⟩, ⟨.polynomial 35, [70, 24, 64], ⟨149, true, (83489/250000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (83489/250000)⟩, ⟨139, true, (173873/500000)⟩, ⟨278, false, (128429/200000)⟩, ⟨269, true, (180133/500000)⟩, ⟨278, true, (5007/12500)⟩, ⟨259, true, (324879/1000000)⟩, ⟨247, true, (405639/1000000)⟩, ⟨124, true, (509663/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 67, [33, 36], ⟨129, true, (64713/500000)⟩⟩, ⟨.polynomial 36, [41], ⟨13, true, (31163/100000)⟩⟩, ⟨.polynomial 37, [36], ⟨134, false, (41437/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 87, 94, 24, 48, 18, 74], ⟨167, true, (53283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 73, 49, 93, 94, 77, 35], ⟨478, true, (131089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 17, 13, 92, 99, 90, 43], ⟨236, true, (127657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 30, 33, 49, 100, 91, 44], ⟨237, true, (235249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [63, 23, 30, 91, 60, 54], ⟨169, false, (490919/1000000)⟩⟩]
def state50 : List Endpoint := [⟨169, false, (490919/1000000)⟩, ⟨237, true, (235249/1000000)⟩, ⟨236, true, (127657/1000000)⟩, ⟨478, true, (131089/1000000)⟩, ⟨167, true, (53283/500000)⟩, ⟨134, false, (41437/62500)⟩, ⟨13, true, (31163/100000)⟩, ⟨129, true, (64713/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 54, 28, 92, 93, 86, 43], ⟨368, true, (63679/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 75, 31, 32, 46, 43, 82], ⟨456, true, (155913/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 76, 32, 33, 16, 81, 5], ⟨467, true, (34767/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [47, 75, 92, 31, 91, 23], ⟨789, true, (35257/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [14, 54, 34, 32, 95, 37, 41], ⟨469, true, (5339/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 25, 16, 35, 106, 52, 101], ⟨16, true, (221073/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [66, 2, 95, 18, 107, 53, 102], ⟨17, true, (126061/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [67, 3, 96, 19, 47, 101], ⟨79, true, (94037/1000000)⟩⟩]
def state51 : List Endpoint := [⟨79, true, (94037/1000000)⟩, ⟨17, true, (126061/1000000)⟩, ⟨16, true, (221073/1000000)⟩, ⟨469, true, (5339/25000)⟩, ⟨789, true, (35257/250000)⟩, ⟨467, true, (34767/250000)⟩, ⟨456, true, (155913/1000000)⟩, ⟨368, true, (63679/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [68, 4, 97, 20, 44, 71], ⟨247, false, (630439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 86, 88, 58, 68, 14], ⟨347, false, (261327/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [65, 83, 43, 89, 28, 16, 27], ⟨37, true, (179363/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [66, 84, 44, 90, 110, 5, 27], ⟨67, true, (172277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 85, 45, 91, 110, 59, 106], ⟨78, true, (191461/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 86, 46, 92, 91, 87, 33], ⟨678, true, (53049/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 86, 87, 18, 56, 12, 94], ⟨457, true, (151143/1000000)⟩⟩, ⟨.polynomial 0, [4, 7, 97], ⟨39, true, (545763/1000000)⟩⟩]
def state52 : List Endpoint := [⟨39, true, (545763/1000000)⟩, ⟨457, true, (151143/1000000)⟩, ⟨678, true, (53049/500000)⟩, ⟨78, true, (191461/500000)⟩, ⟨67, true, (172277/1000000)⟩, ⟨37, true, (179363/500000)⟩, ⟨347, false, (261327/500000)⟩, ⟨247, false, (630439/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [42, 8, 49], ⟨49, true, (3799/8000)⟩⟩, ⟨.polynomial 41, [114, 10, 94], ⟨15, true, (312061/1000000)⟩⟩, ⟨.polynomial 42, [12, 113, 92], ⟨18, true, (407073/1000000)⟩⟩, ⟨.polynomial 43, [7, 11, 91], ⟨69, true, (179657/500000)⟩⟩, ⟨.polynomial 68, [21, 109, 102], ⟨239, true, (421249/1000000)⟩⟩, ⟨.polynomial 44, [113, 111, 19], ⟨245, true, (341913/1000000)⟩⟩, ⟨.polynomial 45, [85, 114, 17], ⟨269, false, (284707/500000)⟩⟩, ⟨.polynomial 46, [50, 107, 20], ⟨347, true, (340507/1000000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (340507/1000000)⟩, ⟨269, false, (284707/500000)⟩, ⟨245, true, (341913/1000000)⟩, ⟨239, true, (421249/1000000)⟩, ⟨69, true, (179657/500000)⟩, ⟨18, true, (407073/1000000)⟩, ⟨15, true, (312061/1000000)⟩, ⟨49, true, (3799/8000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨347, true, (340507/1000000)⟩, ⟨269, false, (284707/500000)⟩, ⟨245, true, (341913/1000000)⟩, ⟨239, true, (421249/1000000)⟩, ⟨69, true, (179657/500000)⟩, ⟨18, true, (407073/1000000)⟩, ⟨15, true, (312061/1000000)⟩, ⟨49, true, (3799/8000)⟩, ⟨39, true, (545763/1000000)⟩, ⟨457, true, (151143/1000000)⟩, ⟨678, true, (53049/500000)⟩, ⟨78, true, (191461/500000)⟩, ⟨67, true, (172277/1000000)⟩, ⟨37, true, (179363/500000)⟩, ⟨347, false, (261327/500000)⟩, ⟨247, false, (630439/1000000)⟩, ⟨17, true, (126061/1000000)⟩, ⟨16, true, (221073/1000000)⟩, ⟨469, true, (5339/25000)⟩, ⟨789, true, (35257/250000)⟩, ⟨467, true, (34767/250000)⟩, ⟨368, true, (63679/500000)⟩, ⟨169, false, (490919/1000000)⟩, ⟨237, true, (235249/1000000)⟩, ⟨236, true, (127657/1000000)⟩, ⟨478, true, (131089/1000000)⟩, ⟨167, true, (53283/500000)⟩, ⟨134, false, (41437/62500)⟩, ⟨13, true, (31163/100000)⟩, ⟨129, true, (64713/500000)⟩, ⟨149, true, (83489/250000)⟩, ⟨139, true, (173873/500000)⟩, ⟨269, true, (180133/500000)⟩, ⟨259, true, (324879/1000000)⟩, ⟨124, true, (509663/1000000)⟩, ⟨34, true, (357587/1000000)⟩, ⟨24, true, (88387/250000)⟩, ⟨689, true, (85227/500000)⟩, ⟨178, true, (1946/15625)⟩, ⟨146, true, (6839/40000)⟩, ⟨346, true, (108439/1000000)⟩, ⟨267, true, (87133/500000)⟩, ⟨26, true, (41887/250000)⟩, ⟨268, true, (120403/1000000)⟩, ⟨589, true, (114479/1000000)⟩, ⟨14, true, (276061/1000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 42, 43, 44, 45, 48, 51, 52, 53, 54, 58, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [40, 74, 18], ⟨349, true, (414999/1000000)⟩⟩, ⟨.polynomial 48, [76, 22, 11], ⟨378, true, (40807/125000)⟩⟩, ⟨.polynomial 49, [23, 76, 39], ⟨389, true, (97703/250000)⟩⟩, ⟨.polynomial 50, [12, 73, 71], ⟨145, true, (337143/1000000)⟩⟩, ⟨.polynomial 51, [30, 68, 67], ⟨169, true, (146283/500000)⟩⟩, ⟨.polynomial 52, [43, 69, 24], ⟨189, true, (89643/250000)⟩⟩, ⟨.polynomial 4, [42, 35, 98, 88, 61], ⟨29, true, (63473/500000)⟩⟩, ⟨.polynomial 69, [52, 79, 96, 3, 67], ⟨148, true, (173531/1000000)⟩⟩]
def state54 : List Endpoint := [⟨148, true, (173531/1000000)⟩, ⟨29, true, (63473/500000)⟩, ⟨189, true, (89643/250000)⟩, ⟨169, true, (146283/500000)⟩, ⟨145, true, (337143/1000000)⟩, ⟨389, true, (97703/250000)⟩, ⟨378, true, (40807/125000)⟩, ⟨349, true, (414999/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [36, 4, 14, 86, 57], ⟨14, true, (55319/200000)⟩⟩, ⟨.polynomial 55, [98, 53, 94, 81, 66], ⟨489, true, (55139/500000)⟩⟩, ⟨.polynomial 10, [94, 0, 89, 87, 58], ⟨248, true, (54201/500000)⟩⟩, ⟨.polynomial 76, [4, 30, 96, 91, 62], ⟨79, true, (47059/500000)⟩⟩, ⟨.polynomial 77, [45, 2, 91, 83, 66], ⟨589, true, (114579/1000000)⟩⟩, ⟨.polynomial 56, [95, 76, 93, 31, 14], ⟨479, true, (148227/1000000)⟩⟩, ⟨.polynomial 57, [94, 51, 93, 77, 15], ⟨789, true, (141187/1000000)⟩⟩, ⟨.polynomial 70, [99, 19, 12, 57, 18, 101, 66], ⟨36, true, (157621/1000000)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (157621/1000000)⟩, ⟨789, true, (141187/1000000)⟩, ⟨479, true, (148227/1000000)⟩, ⟨589, true, (114579/1000000)⟩, ⟨79, true, (47059/500000)⟩, ⟨248, true, (54201/500000)⟩, ⟨489, true, (55139/500000)⟩, ⟨14, true, (55319/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [21, 48, 10, 58, 103, 59, 72], ⟨126, true, (249093/1000000)⟩⟩, ⟨.polynomial 78, [42, 41, 15, 100, 94, 58, 31], ⟨268, true, (24223/200000)⟩⟩, ⟨.polynomial 71, [54, 93, 101, 31, 108, 41, 32], ⟨26, true, (843/5000)⟩⟩, ⟨.polynomial 20, [82, 53, 99, 58, 51, 89, 65], ⟨267, true, (176031/1000000)⟩⟩, ⟨.polynomial 61, [104, 38, 17, 103, 23, 89, 71], ⟨346, true, (108887/1000000)⟩⟩, ⟨.polynomial 21, [112, 91, 27, 21, 49, 30, 70], ⟨47, true, (233733/1000000)⟩⟩, ⟨.polynomial 72, [58, 88, 104, 110, 15, 31, 81], ⟨257, true, (69597/500000)⟩⟩, ⟨.polynomial 23, [112, 18, 13, 40, 30, 88, 79], ⟨146, true, (85821/500000)⟩⟩]
def state56 : List Endpoint := [⟨146, true, (85821/500000)⟩, ⟨257, true, (69597/500000)⟩, ⟨47, true, (233733/1000000)⟩, ⟨346, true, (108887/1000000)⟩, ⟨267, true, (176031/1000000)⟩, ⟨26, true, (843/5000)⟩, ⟨268, true, (24223/200000)⟩, ⟨126, true, (249093/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 73, [60, 88, 106, 40, 17, 94, 83], ⟨127, true, (39443/250000)⟩⟩, ⟨.polynomial 81, [60, 89, 24, 41, 33, 95, 84], ⟨137, true, (162731/1000000)⟩⟩, ⟨.polynomial 24, [115, 90, 16, 42, 111, 96, 85], ⟨178, true, (12461/100000)⟩⟩, ⟨.polynomial 62, [57, 48, 58, 96, 26, 92, 54], ⟨689, true, (21393/125000)⟩⟩, ⟨.polynomial 27, [9, 118, 111], ⟨24, true, (1773/5000)⟩⟩, ⟨.polynomial 63, [13, 119, 8], ⟨34, true, (89877/250000)⟩⟩, ⟨.polynomial 79, [43, 18, 103], ⟨39, true, (136461/250000)⟩⟩, ⟨.polynomial 30, [43, 19, 94], ⟨69, true, (71879/200000)⟩⟩]
def state57 : List Endpoint := [⟨69, true, (71879/200000)⟩, ⟨39, true, (136461/250000)⟩, ⟨34, true, (89877/250000)⟩, ⟨24, true, (1773/5000)⟩, ⟨689, true, (21393/125000)⟩, ⟨178, true, (12461/100000)⟩, ⟨137, true, (162731/1000000)⟩, ⟨127, true, (39443/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨69, true, (71879/200000)⟩, ⟨39, true, (136461/250000)⟩, ⟨34, true, (89877/250000)⟩, ⟨24, true, (1773/5000)⟩, ⟨689, true, (21393/125000)⟩, ⟨178, true, (12461/100000)⟩, ⟨137, true, (162731/1000000)⟩, ⟨127, true, (39443/250000)⟩, ⟨146, true, (85821/500000)⟩, ⟨257, true, (69597/500000)⟩, ⟨47, true, (233733/1000000)⟩, ⟨346, true, (108887/1000000)⟩, ⟨267, true, (176031/1000000)⟩, ⟨26, true, (843/5000)⟩, ⟨268, true, (24223/200000)⟩, ⟨126, true, (249093/1000000)⟩, ⟨789, true, (141187/1000000)⟩, ⟨479, true, (148227/1000000)⟩, ⟨589, true, (114579/1000000)⟩, ⟨79, true, (47059/500000)⟩, ⟨248, true, (54201/500000)⟩, ⟨489, true, (55139/500000)⟩, ⟨14, true, (55319/200000)⟩, ⟨148, true, (173531/1000000)⟩, ⟨29, true, (63473/500000)⟩, ⟨169, true, (146283/500000)⟩, ⟨145, true, (337143/1000000)⟩, ⟨378, true, (40807/125000)⟩, ⟨269, false, (284707/500000)⟩, ⟨245, true, (341913/1000000)⟩, ⟨239, true, (421249/1000000)⟩, ⟨18, true, (407073/1000000)⟩, ⟨15, true, (312061/1000000)⟩, ⟨457, true, (151143/1000000)⟩, ⟨678, true, (53049/500000)⟩, ⟨78, true, (191461/500000)⟩, ⟨247, false, (630439/1000000)⟩, ⟨17, true, (126061/1000000)⟩, ⟨467, true, (34767/250000)⟩, ⟨169, false, (490919/1000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 33, 34, 35, 37, 38, 41, 42, 43, 47, 48, 52, 54, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [77, 15, 8], ⟨124, true, (102747/200000)⟩⟩, ⟨.polynomial 64, [78, 13, 39], ⟨247, true, (408099/1000000)⟩⟩, ⟨.polynomial 75, [11, 76, 62], ⟨259, true, (162597/500000)⟩⟩, ⟨.polynomial 66, [15, 17, 37], ⟨278, true, (100811/250000)⟩⟩, ⟨.polynomial 32, [16, 78, 61], ⟨269, true, (362031/1000000)⟩⟩, ⟨.polynomial 80, [79, 50, 21], ⟨278, false, (641787/1000000)⟩⟩, ⟨.polynomial 33, [12, 73, 64], ⟨139, true, (348731/1000000)⟩⟩, ⟨.polynomial 35, [71, 24, 65], ⟨149, true, (334227/1000000)⟩⟩]
def state58 : List Endpoint := [⟨149, true, (334227/1000000)⟩, ⟨139, true, (348731/1000000)⟩, ⟨278, false, (641787/1000000)⟩, ⟨269, true, (362031/1000000)⟩, ⟨278, true, (100811/250000)⟩, ⟨259, true, (162597/500000)⟩, ⟨247, true, (408099/1000000)⟩, ⟨124, true, (102747/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [33, 36], ⟨129, true, (3243/25000)⟩⟩, ⟨.polynomial 36, [41], ⟨13, true, (312061/1000000)⟩⟩, ⟨.polynomial 37, [36], ⟨134, false, (662857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 88, 95, 24, 48, 18, 75], ⟨167, true, (53357/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [64, 74, 49, 94, 95, 78, 35], ⟨478, true, (131113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 17, 13, 93, 100, 91, 43], ⟨236, true, (31973/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 30, 33, 49, 101, 92, 44], ⟨237, true, (236667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 53, 27, 92, 93, 86, 42], ⟨368, true, (63719/500000)⟩⟩]
def state59 : List Endpoint := [⟨368, true, (63719/500000)⟩, ⟨237, true, (236667/1000000)⟩, ⟨236, true, (31973/250000)⟩, ⟨478, true, (131113/1000000)⟩, ⟨167, true, (53357/500000)⟩, ⟨134, false, (662857/1000000)⟩, ⟨13, true, (312061/1000000)⟩, ⟨129, true, (3243/25000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 75, 30, 31, 45, 42, 82], ⟨456, true, (15619/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 76, 31, 32, 15, 81, 4], ⟨467, true, (27901/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [46, 75, 92, 30, 91, 22], ⟨789, true, (1413/10000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [13, 53, 33, 31, 95, 36, 40], ⟨469, true, (106969/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 24, 15, 34, 106, 51, 101], ⟨16, true, (222803/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [66, 2, 95, 17, 107, 52, 102], ⟨17, true, (15793/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [67, 3, 96, 18, 46, 101], ⟨79, true, (94157/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [68, 4, 97, 19, 43, 71], ⟨247, false, (315083/500000)⟩⟩]
def state60 : List Endpoint := [⟨247, false, (315083/500000)⟩, ⟨79, true, (94157/1000000)⟩, ⟨17, true, (15793/125000)⟩, ⟨16, true, (222803/1000000)⟩, ⟨469, true, (106969/500000)⟩, ⟨789, true, (1413/10000)⟩, ⟨467, true, (27901/200000)⟩, ⟨456, true, (15619/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 86, 88, 57, 68, 13], ⟨347, false, (522563/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [65, 83, 42, 89, 27, 15, 26], ⟨37, true, (17981/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [66, 84, 43, 90, 110, 5, 26], ⟨67, true, (86519/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 85, 44, 91, 110, 58, 106], ⟨78, true, (191851/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 86, 45, 92, 91, 87, 32], ⟨678, true, (21243/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [68, 86, 87, 17, 55, 12, 94], ⟨457, true, (151221/1000000)⟩⟩, ⟨.polynomial 0, [4, 7, 97], ⟨39, true, (546777/1000000)⟩⟩, ⟨.polynomial 40, [41, 8, 48], ⟨49, true, (476117/1000000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (476117/1000000)⟩, ⟨39, true, (546777/1000000)⟩, ⟨457, true, (151221/1000000)⟩, ⟨678, true, (21243/200000)⟩, ⟨78, true, (191851/500000)⟩, ⟨67, true, (86519/500000)⟩, ⟨37, true, (17981/50000)⟩, ⟨347, false, (522563/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨49, true, (476117/1000000)⟩, ⟨39, true, (546777/1000000)⟩, ⟨457, true, (151221/1000000)⟩, ⟨678, true, (21243/200000)⟩, ⟨78, true, (191851/500000)⟩, ⟨67, true, (86519/500000)⟩, ⟨37, true, (17981/50000)⟩, ⟨347, false, (522563/1000000)⟩, ⟨247, false, (315083/500000)⟩, ⟨79, true, (94157/1000000)⟩, ⟨17, true, (15793/125000)⟩, ⟨16, true, (222803/1000000)⟩, ⟨469, true, (106969/500000)⟩, ⟨789, true, (1413/10000)⟩, ⟨467, true, (27901/200000)⟩, ⟨456, true, (15619/100000)⟩, ⟨368, true, (63719/500000)⟩, ⟨237, true, (236667/1000000)⟩, ⟨236, true, (31973/250000)⟩, ⟨478, true, (131113/1000000)⟩, ⟨167, true, (53357/500000)⟩, ⟨134, false, (662857/1000000)⟩, ⟨13, true, (312061/1000000)⟩, ⟨129, true, (3243/25000)⟩, ⟨149, true, (334227/1000000)⟩, ⟨139, true, (348731/1000000)⟩, ⟨269, true, (362031/1000000)⟩, ⟨259, true, (162597/500000)⟩, ⟨124, true, (102747/200000)⟩, ⟨34, true, (89877/250000)⟩, ⟨24, true, (1773/5000)⟩, ⟨689, true, (21393/125000)⟩, ⟨178, true, (12461/100000)⟩, ⟨146, true, (85821/500000)⟩, ⟨346, true, (108887/1000000)⟩, ⟨267, true, (176031/1000000)⟩, ⟨26, true, (843/5000)⟩, ⟨268, true, (24223/200000)⟩, ⟨589, true, (114579/1000000)⟩, ⟨14, true, (55319/200000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433693/500000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43213152671/100000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26547/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 34, 35, 36, 37, 40, 43, 44, 45, 46, 50, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 41, [82, 10, 62], ⟨15, true, (39043/125000)⟩⟩, ⟨.polynomial 42, [12, 81, 60], ⟨18, true, (408803/1000000)⟩⟩, ⟨.polynomial 43, [7, 11, 59], ⟨69, true, (72039/200000)⟩⟩, ⟨.polynomial 68, [20, 77, 70], ⟨239, true, (422667/1000000)⟩⟩, ⟨.polynomial 44, [81, 79, 19], ⟨245, true, (34219/100000)⟩⟩, ⟨.polynomial 45, [53, 82, 17], ⟨269, false, (142259/250000)⟩⟩, ⟨.polynomial 46, [40, 75, 20], ⟨347, true, (21337/62500)⟩⟩, ⟨.polynomial 47, [41, 75, 19], ⟨349, true, (16633/40000)⟩⟩]
def state62 : List Endpoint := [⟨349, true, (16633/40000)⟩, ⟨347, true, (21337/62500)⟩, ⟨269, false, (142259/250000)⟩, ⟨245, true, (34219/100000)⟩, ⟨239, true, (422667/1000000)⟩, ⟨69, true, (72039/200000)⟩, ⟨18, true, (408803/1000000)⟩, ⟨15, true, (39043/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 48, [77, 24, 11], ⟨378, true, (326653/1000000)⟩⟩, ⟨.polynomial 49, [25, 77, 40], ⟨389, true, (195791/500000)⟩⟩, ⟨.polynomial 50, [12, 74, 72], ⟨145, true, (337221/1000000)⟩⟩, ⟨.polynomial 51, [31, 69, 68], ⟨169, true, (146357/500000)⟩⟩, ⟨.polynomial 52, [44, 70, 25], ⟨189, true, (35891/100000)⟩⟩, ⟨.polynomial 4, [43, 36, 99, 89, 62], ⟨29, true, (127223/1000000)⟩⟩, ⟨.polynomial 69, [53, 80, 97, 3, 68], ⟨148, true, (86817/500000)⟩⟩, ⟨.polynomial 53, [37, 4, 14, 87, 58], ⟨14, true, (69233/250000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (69233/250000)⟩, ⟨148, true, (86817/500000)⟩, ⟨29, true, (127223/1000000)⟩, ⟨189, true, (35891/100000)⟩, ⟨169, true, (146357/500000)⟩, ⟨145, true, (337221/1000000)⟩, ⟨389, true, (195791/500000)⟩, ⟨378, true, (326653/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [99, 54, 95, 82, 67], ⟨489, true, (11031/100000)⟩⟩, ⟨.polynomial 10, [95, 0, 90, 88, 59], ⟨248, true, (108407/1000000)⟩⟩, ⟨.polynomial 76, [4, 31, 97, 92, 63], ⟨79, true, (47101/500000)⟩⟩, ⟨.polynomial 77, [46, 2, 92, 84, 67], ⟨589, true, (114631/1000000)⟩⟩, ⟨.polynomial 56, [96, 77, 94, 32, 14], ⟨479, true, (37097/250000)⟩⟩, ⟨.polynomial 57, [95, 52, 94, 78, 15], ⟨789, true, (70697/500000)⟩⟩, ⟨.polynomial 70, [100, 19, 12, 58, 18, 102, 67], ⟨36, true, (79241/500000)⟩⟩, ⟨.polynomial 59, [21, 49, 10, 59, 104, 60, 73], ⟨126, true, (125601/500000)⟩⟩]
def state64 : List Endpoint := [⟨126, true, (125601/500000)⟩, ⟨36, true, (79241/500000)⟩, ⟨789, true, (70697/500000)⟩, ⟨479, true, (37097/250000)⟩, ⟨589, true, (114631/1000000)⟩, ⟨79, true, (47101/500000)⟩, ⟨248, true, (108407/1000000)⟩, ⟨489, true, (11031/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 78, [43, 42, 15, 101, 95, 59, 31], ⟨268, true, (2431/20000)⟩⟩, ⟨.polynomial 71, [55, 94, 102, 31, 109, 42, 32], ⟨26, true, (42307/250000)⟩⟩, ⟨.polynomial 20, [83, 54, 100, 59, 52, 90, 66], ⟨267, true, (177131/1000000)⟩⟩, ⟨.polynomial 61, [105, 39, 17, 104, 23, 90, 72], ⟨346, true, (2729/25000)⟩⟩, ⟨.polynomial 21, [113, 92, 27, 21, 50, 30, 71], ⟨47, true, (117133/500000)⟩⟩, ⟨.polynomial 23, [112, 17, 12, 40, 29, 88, 79], ⟨146, true, (172047/1000000)⟩⟩, ⟨.polynomial 73, [60, 88, 106, 40, 16, 94, 83], ⟨127, true, (79077/500000)⟩⟩, ⟨.polynomial 81, [60, 89, 23, 41, 32, 95, 84], ⟨137, true, (81661/500000)⟩⟩]
def state65 : List Endpoint := [⟨137, true, (81661/500000)⟩, ⟨127, true, (79077/500000)⟩, ⟨146, true, (172047/1000000)⟩, ⟨47, true, (117133/500000)⟩, ⟨346, true, (2729/25000)⟩, ⟨267, true, (177131/1000000)⟩, ⟨26, true, (42307/250000)⟩, ⟨268, true, (2431/20000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨137, true, (81661/500000)⟩, ⟨127, true, (79077/500000)⟩, ⟨146, true, (172047/1000000)⟩, ⟨47, true, (117133/500000)⟩, ⟨346, true, (2729/25000)⟩, ⟨267, true, (177131/1000000)⟩, ⟨26, true, (42307/250000)⟩, ⟨268, true, (2431/20000)⟩, ⟨126, true, (125601/500000)⟩, ⟨36, true, (79241/500000)⟩, ⟨789, true, (70697/500000)⟩, ⟨479, true, (37097/250000)⟩, ⟨589, true, (114631/1000000)⟩, ⟨79, true, (47101/500000)⟩, ⟨248, true, (108407/1000000)⟩, ⟨489, true, (11031/100000)⟩, ⟨14, true, (69233/250000)⟩, ⟨148, true, (86817/500000)⟩, ⟨29, true, (127223/1000000)⟩, ⟨169, true, (146357/500000)⟩, ⟨145, true, (337221/1000000)⟩, ⟨378, true, (326653/1000000)⟩, ⟨349, true, (16633/40000)⟩, ⟨269, false, (142259/250000)⟩, ⟨245, true, (34219/100000)⟩, ⟨239, true, (422667/1000000)⟩, ⟨18, true, (408803/1000000)⟩, ⟨15, true, (39043/125000)⟩, ⟨457, true, (151221/1000000)⟩, ⟨678, true, (21243/200000)⟩, ⟨78, true, (191851/500000)⟩, ⟨67, true, (86519/500000)⟩, ⟨37, true, (17981/50000)⟩, ⟨247, false, (315083/500000)⟩, ⟨17, true, (15793/125000)⟩, ⟨467, true, (27901/200000)⟩, ⟨368, true, (63719/500000)⟩, ⟨134, false, (662857/1000000)⟩, ⟨149, true, (334227/1000000)⟩, ⟨139, true, (348731/1000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (109837213233/200000000000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 40, 42, 46, 48, 53, 56, 57, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 24, [80, 56, 15, 34, 76, 62, 51], ⟨178, true, (31163/250000)⟩⟩, ⟨.polynomial 62, [39, 37, 40, 62, 23, 58, 38], ⟨689, true, (6861/40000)⟩⟩, ⟨.polynomial 27, [8, 83, 76], ⟨24, true, (88807/250000)⟩⟩, ⟨.polynomial 63, [12, 84, 7], ⟨34, true, (180321/500000)⟩⟩, ⟨.polynomial 79, [36, 17, 69], ⟨39, true, (273411/500000)⟩⟩, ⟨.polynomial 30, [36, 18, 60], ⟨69, true, (4503/12500)⟩⟩, ⟨.polynomial 74, [80, 14, 8], ⟨124, true, (516249/1000000)⟩⟩, ⟨.polynomial 64, [81, 12, 42], ⟨247, true, (102409/250000)⟩⟩]
def state66 : List Endpoint := [⟨247, true, (102409/250000)⟩, ⟨124, true, (516249/1000000)⟩, ⟨69, true, (4503/12500)⟩, ⟨39, true, (273411/500000)⟩, ⟨34, true, (180321/500000)⟩, ⟨24, true, (88807/250000)⟩, ⟨689, true, (6861/40000)⟩, ⟨178, true, (31163/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [13, 15, 37], ⟨278, true, (12653/31250)⟩⟩, ⟨.polynomial 32, [14, 80, 64], ⟨269, true, (363131/1000000)⟩⟩, ⟨.polynomial 80, [81, 53, 20], ⟨278, false, (32079/50000)⟩⟩, ⟨.polynomial 33, [11, 76, 67], ⟨139, true, (174661/500000)⟩⟩, ⟨.polynomial 35, [74, 23, 68], ⟨149, true, (83597/250000)⟩⟩, ⟨.polynomial 67, [32, 36], ⟨129, true, (64947/500000)⟩⟩, ⟨.polynomial 36, [41], ⟨13, true, (39043/125000)⟩⟩, ⟨.polynomial 37, [35], ⟨134, false, (662779/1000000)⟩⟩]
def state67 : List Endpoint := [⟨134, false, (662779/1000000)⟩, ⟨13, true, (39043/125000)⟩, ⟨129, true, (64947/500000)⟩, ⟨149, true, (83597/250000)⟩, ⟨139, true, (174661/500000)⟩, ⟨278, false, (32079/50000)⟩, ⟨269, true, (363131/1000000)⟩, ⟨278, true, (12653/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [70, 90, 97, 22, 50, 17, 78], ⟨167, true, (106807/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 77, 51, 96, 97, 81, 34], ⟨478, true, (16391/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 16, 12, 95, 101, 93, 43], ⟨236, true, (128043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [67, 29, 32, 49, 102, 94, 44], ⟨237, true, (118791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [67, 22, 28, 94, 64, 60], ⟨169, false, (245459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 56, 26, 95, 96, 90, 42], ⟨368, true, (63741/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [67, 79, 29, 30, 46, 42, 86], ⟨456, true, (3909/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [68, 80, 30, 31, 15, 85, 5], ⟨467, true, (139777/1000000)⟩⟩]
def state68 : List Endpoint := [⟨467, true, (139777/1000000)⟩, ⟨456, true, (3909/25000)⟩, ⟨368, true, (63741/500000)⟩, ⟨169, false, (245459/500000)⟩, ⟨237, true, (118791/500000)⟩, ⟨236, true, (128043/1000000)⟩, ⟨478, true, (16391/125000)⟩, ⟨167, true, (106807/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [47, 79, 95, 29, 94, 22], ⟨789, true, (8841/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [14, 54, 32, 30, 98, 36, 40], ⟨469, true, (42831/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [69, 24, 16, 33, 108, 52, 104], ⟨16, true, (111957/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [70, 2, 98, 18, 109, 53, 105], ⟨17, true, (1977/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [71, 3, 99, 19, 46, 104], ⟨79, true, (5889/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [72, 4, 100, 20, 43, 75], ⟨247, false, (630009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 90, 92, 58, 72, 14], ⟨347, false, (522511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [71, 87, 42, 93, 27, 16, 26], ⟨37, true, (72033/200000)⟩⟩]
def state69 : List Endpoint := [⟨37, true, (72033/200000)⟩, ⟨347, false, (522511/1000000)⟩, ⟨247, false, (630009/1000000)⟩, ⟨79, true, (5889/62500)⟩, ⟨17, true, (1977/15625)⟩, ⟨16, true, (111957/500000)⟩, ⟨469, true, (42831/200000)⟩, ⟨789, true, (8841/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨37, true, (72033/200000)⟩, ⟨347, false, (522511/1000000)⟩, ⟨247, false, (630009/1000000)⟩, ⟨79, true, (5889/62500)⟩, ⟨17, true, (1977/15625)⟩, ⟨16, true, (111957/500000)⟩, ⟨469, true, (42831/200000)⟩, ⟨789, true, (8841/62500)⟩, ⟨467, true, (139777/1000000)⟩, ⟨456, true, (3909/25000)⟩, ⟨368, true, (63741/500000)⟩, ⟨169, false, (245459/500000)⟩, ⟨237, true, (118791/500000)⟩, ⟨236, true, (128043/1000000)⟩, ⟨478, true, (16391/125000)⟩, ⟨167, true, (106807/1000000)⟩, ⟨134, false, (662779/1000000)⟩, ⟨129, true, (64947/500000)⟩, ⟨149, true, (83597/250000)⟩, ⟨139, true, (174661/500000)⟩, ⟨269, true, (363131/1000000)⟩, ⟨124, true, (516249/1000000)⟩, ⟨69, true, (4503/12500)⟩, ⟨34, true, (180321/500000)⟩, ⟨24, true, (88807/250000)⟩, ⟨689, true, (6861/40000)⟩, ⟨178, true, (31163/250000)⟩, ⟨146, true, (172047/1000000)⟩, ⟨47, true, (117133/500000)⟩, ⟨346, true, (2729/25000)⟩, ⟨267, true, (177131/1000000)⟩, ⟨26, true, (42307/250000)⟩, ⟨268, true, (2431/20000)⟩, ⟨479, true, (37097/250000)⟩, ⟨589, true, (114631/1000000)⟩, ⟨14, true, (69233/250000)⟩, ⟨145, true, (337221/1000000)⟩, ⟨18, true, (408803/1000000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨58, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 25, 26, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 43, 44, 48, 52, 58, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 53, 33, 59, 78, 5, 22], ⟨67, true, (86759/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [39, 54, 34, 60, 78, 38, 74], ⟨78, true, (384207/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 55, 35, 61, 60, 56, 27], ⟨678, true, (106279/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 55, 56, 18, 39, 12, 63], ⟨457, true, (37817/250000)⟩⟩, ⟨.polynomial 0, [4, 7, 66], ⟨39, true, (547389/1000000)⟩⟩, ⟨.polynomial 40, [33, 8, 38], ⟨49, true, (238439/500000)⟩⟩, ⟨.polynomial 41, [82, 10, 63], ⟨15, true, (19533/62500)⟩⟩, ⟨.polynomial 42, [12, 81, 61], ⟨18, true, (204957/500000)⟩⟩]
def state70 : List Endpoint := [⟨18, true, (204957/500000)⟩, ⟨15, true, (19533/62500)⟩, ⟨49, true, (238439/500000)⟩, ⟨39, true, (547389/1000000)⟩, ⟨457, true, (37817/250000)⟩, ⟨678, true, (106279/1000000)⟩, ⟨78, true, (384207/1000000)⟩, ⟨67, true, (86759/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 43, [7, 11, 60], ⟨69, true, (180371/500000)⟩⟩, ⟨.polynomial 68, [21, 77, 71], ⟨239, true, (211791/500000)⟩⟩, ⟨.polynomial 44, [81, 79, 19], ⟨245, true, (8559/25000)⟩⟩, ⟨.polynomial 45, [54, 82, 17], ⟨269, false, (568819/1000000)⟩⟩, ⟨.polynomial 47, [41, 75, 18], ⟨349, true, (83263/200000)⟩⟩, ⟨.polynomial 48, [77, 23, 10], ⟨378, true, (326761/1000000)⟩⟩, ⟨.polynomial 49, [24, 77, 39], ⟨389, true, (392007/1000000)⟩⟩, ⟨.polynomial 50, [11, 74, 72], ⟨145, true, (84317/250000)⟩⟩]
def state71 : List Endpoint := [⟨145, true, (84317/250000)⟩, ⟨389, true, (392007/1000000)⟩, ⟨378, true, (326761/1000000)⟩, ⟨349, true, (83263/200000)⟩, ⟨269, false, (568819/1000000)⟩, ⟨245, true, (8559/25000)⟩, ⟨239, true, (211791/500000)⟩, ⟨69, true, (180371/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 51, [31, 69, 68], ⟨169, true, (292807/1000000)⟩⟩, ⟨.polynomial 52, [43, 70, 24], ⟨189, true, (89777/250000)⟩⟩, ⟨.polynomial 4, [42, 35, 97, 88, 62], ⟨29, true, (127387/1000000)⟩⟩, ⟨.polynomial 69, [54, 80, 96, 3, 68], ⟨148, true, (173699/1000000)⟩⟩, ⟨.polynomial 55, [97, 54, 93, 81, 66], ⟨489, true, (55163/500000)⟩⟩, ⟨.polynomial 76, [2, 28, 94, 89, 62], ⟨79, true, (94251/1000000)⟩⟩, ⟨.polynomial 56, [92, 74, 90, 28, 10], ⟨479, true, (464/3125)⟩⟩, ⟨.polynomial 57, [91, 48, 90, 75, 11], ⟨789, true, (14151/100000)⟩⟩]
def state72 : List Endpoint := [⟨789, true, (14151/100000)⟩, ⟨479, true, (464/3125)⟩, ⟨79, true, (94251/1000000)⟩, ⟨489, true, (55163/500000)⟩, ⟨148, true, (173699/1000000)⟩, ⟨29, true, (127387/1000000)⟩, ⟨189, true, (89777/250000)⟩, ⟨169, true, (292807/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 70, [96, 15, 9, 55, 14, 98, 65], ⟨36, true, (159/1000)⟩⟩, ⟨.polynomial 59, [17, 45, 7, 56, 100, 57, 70], ⟨126, true, (252519/1000000)⟩⟩, ⟨.polynomial 78, [40, 39, 12, 97, 92, 56, 27], ⟨268, true, (121819/1000000)⟩⟩, ⟨.polynomial 71, [51, 91, 98, 27, 105, 39, 28], ⟨26, true, (10601/62500)⟩⟩, ⟨.polynomial 20, [80, 49, 96, 55, 48, 87, 66], ⟨267, true, (17781/100000)⟩⟩, ⟨.polynomial 61, [101, 35, 14, 100, 19, 87, 70], ⟨346, true, (4373/40000)⟩⟩, ⟨.polynomial 23, [107, 13, 9, 35, 24, 84, 75], ⟨146, true, (86151/500000)⟩⟩, ⟨.polynomial 73, [55, 84, 101, 35, 12, 90, 79], ⟨127, true, (79197/500000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (79197/500000)⟩, ⟨146, true, (86151/500000)⟩, ⟨346, true, (4373/40000)⟩, ⟨267, true, (17781/100000)⟩, ⟨26, true, (10601/62500)⟩, ⟨268, true, (121819/1000000)⟩, ⟨126, true, (252519/1000000)⟩, ⟨36, true, (159/1000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨127, true, (79197/500000)⟩, ⟨146, true, (86151/500000)⟩, ⟨346, true, (4373/40000)⟩, ⟨267, true, (17781/100000)⟩, ⟨26, true, (10601/62500)⟩, ⟨268, true, (121819/1000000)⟩, ⟨126, true, (252519/1000000)⟩, ⟨36, true, (159/1000)⟩, ⟨789, true, (14151/100000)⟩, ⟨479, true, (464/3125)⟩, ⟨79, true, (94251/1000000)⟩, ⟨489, true, (55163/500000)⟩, ⟨148, true, (173699/1000000)⟩, ⟨29, true, (127387/1000000)⟩, ⟨169, true, (292807/1000000)⟩, ⟨145, true, (84317/250000)⟩, ⟨378, true, (326761/1000000)⟩, ⟨349, true, (83263/200000)⟩, ⟨269, false, (568819/1000000)⟩, ⟨245, true, (8559/25000)⟩, ⟨239, true, (211791/500000)⟩, ⟨18, true, (204957/500000)⟩, ⟨15, true, (19533/62500)⟩, ⟨39, true, (547389/1000000)⟩, ⟨457, true, (37817/250000)⟩, ⟨678, true, (106279/1000000)⟩, ⟨78, true, (384207/1000000)⟩, ⟨67, true, (86759/500000)⟩, ⟨37, true, (72033/200000)⟩, ⟨247, false, (630009/1000000)⟩, ⟨17, true, (1977/15625)⟩, ⟨467, true, (139777/1000000)⟩, ⟨368, true, (63741/500000)⟩, ⟨169, false, (245459/500000)⟩, ⟨134, false, (662779/1000000)⟩, ⟨149, true, (83597/250000)⟩, ⟨139, true, (174661/500000)⟩, ⟨34, true, (180321/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨128, false, (52141938267/62500000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨89, false, (874893/1000000)⟩, ⟨15, false, (162588469849/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨24, false, (663442890421/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36, 40, 42, 43, 48, 50, 51, 55, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 81, [37, 51, 17, 30, 23, 57, 47], ⟨137, true, (163681/1000000)⟩⟩, ⟨.polynomial 62, [36, 33, 37, 57, 18, 53, 35], ⟨689, true, (687/4000)⟩⟩, ⟨.polynomial 27, [6, 77, 70], ⟨24, true, (11113/31250)⟩⟩, ⟨.polynomial 63, [10, 78, 5], ⟨34, true, (14453/40000)⟩⟩, ⟨.polynomial 79, [32, 14, 64], ⟨39, true, (68427/125000)⟩⟩, ⟨.polynomial 30, [32, 15, 55], ⟨69, true, (360769/1000000)⟩⟩, ⟨.polynomial 74, [74, 12, 7], ⟨124, true, (517821/1000000)⟩⟩, ⟨.polynomial 66, [10, 12, 32], ⟨278, true, (101477/250000)⟩⟩]
def state74 : List Endpoint := [⟨278, true, (101477/250000)⟩, ⟨124, true, (517821/1000000)⟩, ⟨69, true, (360769/1000000)⟩, ⟨39, true, (68427/125000)⟩, ⟨34, true, (14453/40000)⟩, ⟨24, true, (11113/31250)⟩, ⟨689, true, (687/4000)⟩, ⟨137, true, (163681/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 32, [11, 74, 58], ⟨269, true, (36381/100000)⟩⟩, ⟨.polynomial 80, [75, 50, 17], ⟨278, false, (80183/125000)⟩⟩, ⟨.polynomial 33, [9, 70, 61], ⟨139, true, (349681/1000000)⟩⟩, ⟨.polynomial 35, [68, 20, 62], ⟨149, true, (4181/12500)⟩⟩, ⟨.polynomial 67, [26, 30], ⟨129, true, (129997/1000000)⟩⟩, ⟨.polynomial 36, [35], ⟨13, true, (19533/62500)⟩⟩, ⟨.polynomial 37, [29], ⟨134, false, (165683/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [64, 83, 90, 19, 45, 15, 72], ⟨167, true, (53433/500000)⟩⟩]
def state75 : List Endpoint := [⟨167, true, (53433/500000)⟩, ⟨134, false, (165683/250000)⟩, ⟨13, true, (19533/62500)⟩, ⟨129, true, (129997/1000000)⟩, ⟨149, true, (4181/12500)⟩, ⟨139, true, (349681/1000000)⟩, ⟨278, false, (80183/125000)⟩, ⟨269, true, (36381/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 71, 46, 89, 90, 75, 28], ⟨478, true, (131137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 15, 11, 88, 94, 86, 37], ⟨236, true, (6407/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 26, 28, 44, 95, 87, 38], ⟨237, true, (119087/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [48, 50, 22, 87, 88, 83, 35], ⟨368, true, (127507/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [62, 72, 25, 26, 39, 35, 79], ⟨456, true, (9779/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [39, 71, 87, 24, 86, 19], ⟨789, true, (141547/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [12, 47, 27, 25, 89, 31, 33], ⟨469, true, (8571/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 21, 14, 28, 99, 44, 95], ⟨16, true, (11231/50000)⟩⟩]
def state76 : List Endpoint := [⟨16, true, (11231/50000)⟩, ⟨469, true, (8571/40000)⟩, ⟨789, true, (141547/1000000)⟩, ⟨456, true, (9779/62500)⟩, ⟨368, true, (127507/1000000)⟩, ⟨237, true, (119087/500000)⟩, ⟨236, true, (6407/50000)⟩, ⟨478, true, (131137/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨16, true, (11231/50000)⟩, ⟨469, true, (8571/40000)⟩, ⟨789, true, (141547/1000000)⟩, ⟨456, true, (9779/62500)⟩, ⟨368, true, (127507/1000000)⟩, ⟨237, true, (119087/500000)⟩, ⟨236, true, (6407/50000)⟩, ⟨478, true, (131137/1000000)⟩, ⟨167, true, (53433/500000)⟩, ⟨134, false, (165683/250000)⟩, ⟨13, true, (19533/62500)⟩, ⟨129, true, (129997/1000000)⟩, ⟨149, true, (4181/12500)⟩, ⟨139, true, (349681/1000000)⟩, ⟨269, true, (36381/100000)⟩, ⟨278, true, (101477/250000)⟩, ⟨124, true, (517821/1000000)⟩, ⟨69, true, (360769/1000000)⟩, ⟨39, true, (68427/125000)⟩, ⟨34, true, (14453/40000)⟩, ⟨24, true, (11113/31250)⟩, ⟨689, true, (687/4000)⟩, ⟨146, true, (86151/500000)⟩, ⟨346, true, (4373/40000)⟩, ⟨267, true, (17781/100000)⟩, ⟨26, true, (10601/62500)⟩, ⟨479, true, (464/3125)⟩, ⟨29, true, (127387/1000000)⟩, ⟨145, true, (84317/250000)⟩, ⟨18, true, (204957/500000)⟩, ⟨457, true, (37817/250000)⟩, ⟨169, false, (245459/500000)⟩, ⟨149, false, (10998515797/20000000000)⟩, ⟨145, false, (56786847329/100000000000)⟩, ⟨345, false, (23453/50000)⟩, ⟨289, false, (437987/500000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (217218256503/250000000000)⟩, ⟨49, false, (418869699681/500000000000)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 33, 37, 39, 45, 48, 57, 62, 63, 64, 65, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [35, 2, 55, 15, 65, 29, 61], ⟨17, true, (25329/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [36, 3, 56, 16, 28, 60], ⟨79, true, (11783/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 47, 49, 32, 36, 11], ⟨347, false, (522479/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [35, 44, 29, 50, 22, 13, 21], ⟨37, true, (360503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [36, 45, 30, 51, 68, 4, 21], ⟨67, true, (8691/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [37, 46, 31, 52, 51, 47, 26], ⟨678, true, (106317/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [37, 46, 47, 14, 34, 9, 54], ⟨457, true, (151297/1000000)⟩⟩, ⟨.polynomial 41, [69, 6, 52], ⟨15, true, (62529/200000)⟩⟩]
def state77 : List Endpoint := [⟨15, true, (62529/200000)⟩, ⟨457, true, (151297/1000000)⟩, ⟨678, true, (106317/1000000)⟩, ⟨67, true, (8691/50000)⟩, ⟨37, true, (360503/1000000)⟩, ⟨347, false, (522479/1000000)⟩, ⟨79, true, (11783/125000)⟩, ⟨17, true, (25329/200000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 42, [8, 68, 50], ⟨18, true, (20531/50000)⟩⟩, ⟨.polynomial 43, [4, 7, 49], ⟨69, true, (90271/250000)⟩⟩, ⟨.polynomial 68, [15, 65, 59], ⟨239, true, (212087/500000)⟩⟩, ⟨.polynomial 45, [47, 68, 12], ⟨269, false, (568699/1000000)⟩⟩, ⟨.polynomial 47, [35, 62, 13], ⟨349, true, (2083/5000)⟩⟩, ⟨.polynomial 48, [64, 17, 7], ⟨378, true, (40853/125000)⟩⟩, ⟨.polynomial 49, [18, 64, 35], ⟨389, true, (392257/1000000)⟩⟩, ⟨.polynomial 50, [8, 62, 60], ⟨145, true, (337297/1000000)⟩⟩]
def state78 : List Endpoint := [⟨145, true, (337297/1000000)⟩, ⟨389, true, (392257/1000000)⟩, ⟨378, true, (40853/125000)⟩, ⟨349, true, (2083/5000)⟩, ⟨269, false, (568699/1000000)⟩, ⟨239, true, (212087/500000)⟩, ⟨69, true, (90271/250000)⟩, ⟨18, true, (20531/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 4, [36, 27, 81, 72, 53], ⟨29, true, (1992/15625)⟩⟩, ⟨.polynomial 76, [0, 19, 76, 72, 52], ⟨79, true, (2357/25000)⟩⟩, ⟨.polynomial 70, [76, 8, 3, 43, 7, 78, 53], ⟨36, true, (79661/500000)⟩⟩, ⟨.polynomial 78, [26, 25, 5, 76, 72, 43, 16], ⟨268, true, (24397/200000)⟩⟩, ⟨.polynomial 20, [60, 36, 75, 42, 34, 67, 52], ⟨267, true, (89117/500000)⟩⟩, ⟨.polynomial 61, [79, 22, 6, 78, 10, 67, 56], ⟨346, true, (109427/1000000)⟩⟩, ⟨.polynomial 72, [42, 65, 78, 84, 5, 15, 60], ⟨257, true, (27909/200000)⟩⟩, ⟨.polynomial 62, [35, 27, 36, 69, 10, 65, 32], ⟨689, true, (171883/1000000)⟩⟩]
def state79 : List Endpoint := [⟨689, true, (171883/1000000)⟩, ⟨257, true, (27909/200000)⟩, ⟨346, true, (109427/1000000)⟩, ⟨267, true, (89117/500000)⟩, ⟨268, true, (24397/200000)⟩, ⟨36, true, (79661/500000)⟩, ⟨79, true, (2357/25000)⟩, ⟨29, true, (1992/15625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨689, true, (171883/1000000)⟩, ⟨257, true, (27909/200000)⟩, ⟨346, true, (109427/1000000)⟩, ⟨267, true, (89117/500000)⟩, ⟨268, true, (24397/200000)⟩, ⟨36, true, (79661/500000)⟩, ⟨79, true, (2357/25000)⟩, ⟨29, true, (1992/15625)⟩, ⟨145, true, (337297/1000000)⟩, ⟨269, false, (568699/1000000)⟩, ⟨239, true, (212087/500000)⟩, ⟨18, true, (20531/50000)⟩, ⟨15, true, (62529/200000)⟩, ⟨678, true, (106317/1000000)⟩, ⟨67, true, (8691/50000)⟩, ⟨37, true, (360503/1000000)⟩, ⟨289, false, (437987/500000)⟩, ⟨34, false, (389181593463/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (26547/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 16, 18, 19, 20, 59, 63, 64, 66, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 79, [15, 6, 25], ⟨39, true, (547783/1000000)⟩⟩, ⟨.polynomial 82, [35, 7, 21], ⟨59, true, (7007/25000)⟩⟩, ⟨.polynomial 30, [16, 8, 20], ⟨69, true, (3611/10000)⟩⟩, ⟨.polynomial 75, [4, 32, 23], ⟨259, true, (65109/200000)⟩⟩, ⟨.polynomial 66, [7, 8, 17], ⟨278, true, (50817/125000)⟩⟩, ⟨.polynomial 32, [8, 34, 23], ⟨269, true, (182117/500000)⟩⟩, ⟨.polynomial 36, [18], ⟨13, true, (62529/200000)⟩⟩, ⟨.polynomial 37, [15], ⟨134, false, (662703/1000000)⟩⟩]
def state80 : List Endpoint := [⟨134, false, (662703/1000000)⟩, ⟨13, true, (62529/200000)⟩, ⟨269, true, (182117/500000)⟩, ⟨278, true, (50817/125000)⟩, ⟨259, true, (65109/200000)⟩, ⟨69, true, (3611/10000)⟩, ⟨59, true, (7007/25000)⟩, ⟨39, true, (547783/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [25, 10, 44, 13, 20, 34, 16], ⟨156, true, (343773/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [18, 27, 38, 12, 37, 9], ⟨789, true, (70799/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [26, 0, 39, 5, 47, 21, 43], ⟨17, true, (396/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [27, 1, 40, 6, 18, 42], ⟨79, true, (5893/62500)⟩⟩]
def state81 : List Endpoint := [⟨79, true, (5893/62500)⟩, ⟨17, true, (396/3125)⟩, ⟨789, true, (70799/500000)⟩, ⟨156, true, (343773/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-547783/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-62529/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-20531/50000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-7007/25000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-212087/500000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-65109/200000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((662703/1000000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-343773/1000000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-396/3125),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-5893/62500),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-3611/10000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-182117/500000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2]),(-1,[4])]
def factor38 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (547783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((547783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (62529/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((62529/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨18, true, (20531/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((20531/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (7007/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((7007/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (212087/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((212087/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (65109/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((65109/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (662703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((662703/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (343773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((343773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (396/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((396/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (5893/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((5893/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (3611/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((3611/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (182117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((182117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((127503/1000000),(455591/1000000)), ((124831/1000000),(430031/1000000)), ((17201/31250),(106749/125000)), ((106263/250000),(152891/200000)), ((266431/500000),(106749/125000)), ((538123/1000000),(872457/1000000)), ((97813/200000),(106749/125000)), ((27563/125000),(580497/1000000)), ((217831/1000000),(1373/2500)), ((113799/200000),(422819/500000)), ((818831/1000000),1), ((63753/500000),(97257/200000)), ((124831/1000000),(26433/50000)), ((16429/20000),1)]

def box0 : Box := [((125107/1000000),(464273/1000000)), ((62013/500000),(110803/250000)), ((2741/5000),(433693/500000)), ((42467/100000),(165271/200000)), ((26547/50000),(433693/500000)), ((535727/1000000),(874893/1000000)), ((365807/1000000),(433693/500000)), ((3291/15625),(132417/200000)), ((6617/40000),(281923/500000)), ((2711/5000),(857021/1000000)), ((793233/1000000),1), ((125107/1000000),(109471/200000)), ((62013/500000),(547027/1000000)), ((819101/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(547169/1000000)⟩, ⟨1,5,true,(30347/62500)⟩, ⟨2,11,false,(109471/200000)⟩, ⟨3,0,false,(464273/1000000)⟩, ⟨3,5,true,(535727/1000000)⟩, ⟨4,12,false,(547027/1000000)⟩, ⟨5,1,false,(110803/250000)⟩, ⟨5,2,true,(2741/5000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125107/1000000),(464273/1000000)), ((62013/500000),(110803/250000)), ((2741/5000),(433693/500000)), ((42467/100000),(767351/1000000)), ((26547/50000),(433693/500000)), ((535727/1000000),(874893/1000000)), ((365807/1000000),(213799/250000)), ((3291/15625),(318031/500000)), ((10563/62500),(281923/500000)), ((566107/1000000),(426807/500000)), ((409013/500000),1), ((125107/1000000),(109471/200000)), ((62013/500000),(541841/1000000)), ((819101/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(409013/500000)⟩, ⟨7,12,false,(541841/1000000)⟩, ⟨8,3,false,(767351/1000000)⟩, ⟨9,6,false,(213799/250000)⟩, ⟨10,7,false,(318031/500000)⟩, ⟨11,8,true,(10563/62500)⟩, ⟨12,9,false,(426807/500000)⟩, ⟨13,9,true,(566107/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125107/1000000),(464273/1000000)), ((62013/500000),(110803/250000)), ((2741/5000),(213799/250000)), ((42467/100000),(767351/1000000)), ((26547/50000),(433693/500000)), ((535727/1000000),(874893/1000000)), ((24413/50000),(213799/250000)), ((218107/1000000),(62197/100000)), ((108513/500000),(281923/500000)), ((566107/1000000),(426807/500000)), ((409013/500000),1), ((125107/1000000),(109471/200000)), ((62013/500000),(541841/1000000)), ((819101/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(126093/200000)⟩, ⟨15,7,true,(218107/1000000)⟩, ⟨16,8,true,(170287/1000000)⟩, ⟨17,8,true,(108513/500000)⟩, ⟨18,6,true,(425061/1000000)⟩, ⟨19,6,true,(24413/50000)⟩, ⟨20,7,false,(62197/100000)⟩, ⟨21,2,false,(213799/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125107/1000000),(114119/250000)), ((124381/1000000),(110803/250000)), ((2741/5000),(213799/250000)), ((212421/500000),(767351/1000000)), ((66411/125000),(213799/250000)), ((535727/1000000),(872807/1000000)), ((24413/50000),(213799/250000)), ((218107/1000000),(62197/100000)), ((108513/500000),(550881/1000000)), ((566107/1000000),(426807/500000)), ((409013/500000),1), ((125107/1000000),(109471/200000)), ((124381/1000000),(541841/1000000)), ((819101/1000000),1)]
def cutGroup3 : List Cut := [⟨22,4,false,(213799/250000)⟩, ⟨23,5,false,(872807/1000000)⟩, ⟨24,12,true,(124381/1000000)⟩, ⟨25,1,true,(124381/1000000)⟩, ⟨26,3,true,(212421/500000)⟩, ⟨27,0,false,(114119/250000)⟩, ⟨27,4,true,(66411/125000)⟩, ⟨28,8,false,(550881/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25451/200000),(114119/250000)), ((124739/1000000),(110803/250000)), ((548649/1000000),(213799/250000)), ((212421/500000),(767351/1000000)), ((66411/125000),(213799/250000)), ((4303/8000),(872807/1000000)), ((24413/50000),(213799/250000)), ((218107/1000000),(591063/1000000)), ((108513/500000),(550881/1000000)), ((566107/1000000),(426807/500000)), ((409013/500000),1), ((125107/1000000),(488351/1000000)), ((124381/1000000),(534049/1000000)), ((820091/1000000),1)]
def cutGroup4 : List Cut := [⟨29,7,false,(591063/1000000)⟩, ⟨30,0,true,(25451/200000)⟩, ⟨31,1,true,(124739/1000000)⟩, ⟨0,2,true,(548649/1000000)⟩, ⟨2,11,false,(488351/1000000)⟩, ⟨32,13,true,(820091/1000000)⟩, ⟨3,5,true,(4303/8000)⟩, ⟨4,12,false,(534049/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25451/200000),(114119/250000)), ((124739/1000000),(215511/500000)), ((548913/1000000),(106837/125000)), ((212421/500000),(153057/200000)), ((66411/125000),(213799/250000)), ((4303/8000),(872807/1000000)), ((24413/50000),(213799/250000)), ((218107/1000000),(591063/1000000)), ((108513/500000),(550881/1000000)), ((566107/1000000),(426807/500000)), ((818739/1000000),1), ((127317/1000000),(488351/1000000)), ((124739/1000000),(529651/1000000)), ((820091/1000000),1)]
def cutGroup5 : List Cut := [⟨33,12,true,(124739/1000000)⟩, ⟨34,11,true,(127317/1000000)⟩, ⟨5,1,false,(215511/500000)⟩, ⟨5,2,true,(548913/1000000)⟩, ⟨6,10,true,(818739/1000000)⟩, ⟨7,12,false,(529651/1000000)⟩, ⟨35,2,false,(106837/125000)⟩, ⟨8,3,false,(153057/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25451/200000),(114119/250000)), ((124739/1000000),(215511/500000)), ((548913/1000000),(106837/125000)), ((212421/500000),(153057/200000)), ((66411/125000),(106837/125000)), ((4303/8000),(872683/1000000)), ((488973/1000000),(34169/40000)), ((44057/200000),(591063/1000000)), ((217739/1000000),(550881/1000000)), ((568607/1000000),(845949/1000000)), ((818739/1000000),1), ((127317/1000000),(488351/1000000)), ((124739/1000000),(529651/1000000)), ((820091/1000000),1)]
def cutGroup6 : List Cut := [⟨36,5,false,(872683/1000000)⟩, ⟨9,6,false,(34169/40000)⟩, ⟨12,9,false,(845949/1000000)⟩, ⟨13,9,true,(568607/1000000)⟩, ⟨15,7,true,(44057/200000)⟩, ⟨17,8,true,(217739/1000000)⟩, ⟨19,6,true,(488973/1000000)⟩, ⟨37,4,false,(106837/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31851/250000),(114119/250000)), ((62407/500000),(215511/500000)), ((548913/1000000),(170841/200000)), ((106263/250000),(153057/200000)), ((66411/125000),(170841/200000)), ((4303/8000),(87251/100000)), ((488973/1000000),(34169/40000)), ((44057/200000),(591063/1000000)), ((217739/1000000),(550881/1000000)), ((568607/1000000),(845949/1000000)), ((818739/1000000),1), ((31851/250000),(488351/1000000)), ((62407/500000),(529651/1000000)), ((820091/1000000),1)]
def cutGroup7 : List Cut := [⟨38,0,true,(31851/250000)⟩, ⟨39,11,true,(31851/250000)⟩, ⟨21,2,false,(170841/200000)⟩, ⟨22,4,false,(170841/200000)⟩, ⟨23,5,false,(87251/100000)⟩, ⟨24,12,true,(62407/500000)⟩, ⟨25,1,true,(62407/500000)⟩, ⟨26,3,true,(106263/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127503/1000000),(455737/1000000)), ((124831/1000000),(215511/500000)), ((17201/31250),(170841/200000)), ((106263/250000),(153057/200000)), ((66599/125000),(170841/200000)), ((4303/8000),(87251/100000)), ((488973/1000000),(34169/40000)), ((44057/200000),(58131/100000)), ((217739/1000000),(109891/200000)), ((568607/1000000),(845949/1000000)), ((818739/1000000),1), ((31851/250000),(97257/200000)), ((62407/500000),(529651/1000000)), ((820091/1000000),1)]
def cutGroup8 : List Cut := [⟨27,0,false,(455737/1000000)⟩, ⟨27,4,true,(66599/125000)⟩, ⟨28,8,false,(109891/200000)⟩, ⟨29,7,false,(58131/100000)⟩, ⟨30,0,true,(127503/1000000)⟩, ⟨31,1,true,(124831/1000000)⟩, ⟨0,2,true,(17201/31250)⟩, ⟨2,11,false,(97257/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127503/1000000),(455737/1000000)), ((124831/1000000),(430031/1000000)), ((17201/31250),(427091/500000)), ((106263/250000),(153057/200000)), ((66599/125000),(170841/200000)), ((538123/1000000),(87251/100000)), ((488973/1000000),(34169/40000)), ((44057/200000),(58131/100000)), ((217739/1000000),(109891/200000)), ((568607/1000000),(845949/1000000)), ((818831/1000000),1), ((63753/500000),(97257/200000)), ((124831/1000000),(26433/50000)), ((16429/20000),1)]
def cutGroup9 : List Cut := [⟨32,13,true,(16429/20000)⟩, ⟨3,5,true,(538123/1000000)⟩, ⟨33,12,true,(124831/1000000)⟩, ⟨34,11,true,(63753/500000)⟩, ⟨5,1,false,(430031/1000000)⟩, ⟨6,10,true,(818831/1000000)⟩, ⟨7,12,false,(26433/50000)⟩, ⟨35,2,false,(427091/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((127503/1000000),(455737/1000000)), ((124831/1000000),(430031/1000000)), ((17201/31250),(427091/500000)), ((106263/250000),(152891/200000)), ((66599/125000),(170841/200000)), ((538123/1000000),(436247/500000)), ((97813/200000),(106749/125000)), ((27563/125000),(58131/100000)), ((217831/1000000),(109891/200000)), ((113799/200000),(422819/500000)), ((818831/1000000),1), ((63753/500000),(97257/200000)), ((124831/1000000),(26433/50000)), ((16429/20000),1)]
def cutGroup10 : List Cut := [⟨8,3,false,(152891/200000)⟩, ⟨36,5,false,(436247/500000)⟩, ⟨9,6,false,(106749/125000)⟩, ⟨12,9,false,(422819/500000)⟩, ⟨13,9,true,(113799/200000)⟩, ⟨15,7,true,(27563/125000)⟩, ⟨17,8,true,(217831/1000000)⟩, ⟨19,6,true,(97813/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨37,4,false,(427091/500000)⟩, ⟨21,2,false,(106749/125000)⟩, ⟨22,4,false,(106749/125000)⟩, ⟨23,5,false,(872457/1000000)⟩, ⟨27,0,false,(455591/1000000)⟩, ⟨27,4,true,(266431/500000)⟩, ⟨28,8,false,(1373/2500)⟩, ⟨29,7,false,(580497/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-22051195111/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-161663033649/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((8785017/156250000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19981076303/200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-19000391481/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-8677789063/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-63295554403/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-11910022689/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((8760359313/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-32655031767/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((681292983/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((78163366021/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14943969903/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨389, false, (131306276457/200000000000)⟩, ⟨139, false, (169730842041/250000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨349, false, (154984162491/200000000000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨125, false, (799918742177/1000000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (729161/1000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨18, false, (372477/500000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (11239974767/15625000000)⟩, ⟨25, false, (623183815951/1000000000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (53510293051/100000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨345, true, (18251/125000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489498964799/1000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (161663033649/1000000000000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨34, true, (9102609099/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (176856176593/1000000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (26082655743/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((26082655743/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (69804841179/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((69804841179/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (131306276457/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((131306276457/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (169730842041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((169730842041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (106749/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((106749/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (154984162491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((154984162491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (9259989487/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((9259989487/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875169/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875169/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (516080561453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((516080561453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (206062690767/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((206062690767/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (799918742177/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((799918742177/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875169/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875169/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (429487501169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((429487501169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (729161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((729161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (872496625507/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((872496625507/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (372477/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((372477/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436247700707/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436247700707/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (39761547273/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((39761547273/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (835353660781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((835353660781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,4) true (11239974767/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((11239974767/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (623183815951/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((623183815951/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (9193938981/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((9193938981/15625000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53510293051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53510293051/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (55195158821/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-55195158821/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (18251/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-18251/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (489498964799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-489498964799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (161663033649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-161663033649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (54242726613/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-54242726613/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (9102609099/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-9102609099/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (176856176593/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-176856176593/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (-1,[46, 239]), (1,[26, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 65, 40], ⟨39, true, (347663/1000000)⟩⟩, ⟨.polynomial 1, [1, 37, 28], ⟨479, false, (167827/500000)⟩⟩, ⟨.polynomial 2, [84, 75, 81, 79, 24], ⟨13, true, (15323/125000)⟩⟩, ⟨.polynomial 3, [84, 58, 82, 60, 15], ⟨29, true, (21069/200000)⟩⟩, ⟨.polynomial 4, [67, 61, 66, 62, 11], ⟨234, true, (25849/250000)⟩⟩, ⟨.polynomial 5, [0, 38, 62, 52, 10], ⟨248, true, (95697/1000000)⟩⟩, ⟨.polynomial 6, [0, 43, 63, 44, 19], ⟨489, true, (106437/1000000)⟩⟩, ⟨.polynomial 7, [57, 45, 54, 46, 13], ⟨148, true, (72367/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (72367/500000)⟩, ⟨489, true, (106437/1000000)⟩, ⟨248, true, (95697/1000000)⟩, ⟨234, true, (25849/250000)⟩, ⟨29, true, (21069/200000)⟩, ⟨13, true, (15323/125000)⟩, ⟨479, false, (167827/500000)⟩, ⟨39, true, (347663/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 45, 79, 59, 28], ⟨359, true, (132147/1000000)⟩⟩, ⟨.polynomial 9, [88, 48, 82, 69, 19], ⟨14, true, (203167/1000000)⟩⟩, ⟨.polynomial 10, [60, 42, 55, 46, 11], ⟨137, true, (162649/1000000)⟩⟩, ⟨.polynomial 11, [74, 4, 63, 58, 13], ⟨248, true, (14173/125000)⟩⟩, ⟨.polynomial 12, [8, 47, 80, 69, 31], ⟨129, true, (112447/1000000)⟩⟩, ⟨.polynomial 13, [84, 6, 77, 50, 32], ⟨589, true, (28203/250000)⟩⟩, ⟨.polynomial 14, [71, 54, 67, 60, 28], ⟨479, true, (1241/10000)⟩⟩, ⟨.polynomial 15, [57, 96, 81, 10, 14, 74, 26], ⟨36, true, (49777/500000)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (49777/500000)⟩, ⟨479, true, (1241/10000)⟩, ⟨589, true, (28203/250000)⟩, ⟨129, true, (112447/1000000)⟩, ⟨248, true, (14173/125000)⟩, ⟨137, true, (162649/1000000)⟩, ⟨14, true, (203167/1000000)⟩, ⟨359, true, (132147/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 73, 42, 75, 44, 4, 28], ⟨689, true, (142173/1000000)⟩⟩, ⟨.polynomial 17, [46, 74, 51, 4, 9, 71, 24], ⟨146, true, (131837/1000000)⟩⟩, ⟨.polynomial 18, [47, 17, 85, 62, 87, 60, 20], ⟨16, true, (12829/100000)⟩⟩, ⟨.polynomial 19, [58, 59, 51, 65, 55, 10, 22], ⟨457, true, (94537/1000000)⟩⟩, ⟨.polynomial 20, [44, 10, 85, 2, 86, 56, 20], ⟨67, true, (13683/125000)⟩⟩, ⟨.polynomial 21, [61, 81, 74, 71, 83, 57, 21], ⟨237, true, (13483/62500)⟩⟩, ⟨.polynomial 22, [46, 82, 75, 4, 76, 58, 22], ⟨267, true, (160511/1000000)⟩⟩, ⟨.polynomial 23, [100, 59, 96, 71, 20, 3, 27], ⟨47, true, (16379/100000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (16379/100000)⟩, ⟨267, true, (160511/1000000)⟩, ⟨237, true, (13483/62500)⟩, ⟨67, true, (13683/125000)⟩, ⟨457, true, (94537/1000000)⟩, ⟨16, true, (12829/100000)⟩, ⟨146, true, (131837/1000000)⟩, ⟨689, true, (142173/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 59, 97, 81, 103, 61, 34], ⟨49, true, (157277/500000)⟩⟩, ⟨.polynomial 25, [99, 53, 18, 6, 0, 54, 40], ⟨146, true, (27679/200000)⟩⟩, ⟨.polynomial 26, [100, 53, 19, 96, 90, 62, 45], ⟨178, true, (120173/1000000)⟩⟩, ⟨.polynomial 27, [15, 51, 20, 4, 84, 52, 34], ⟨467, true, (105317/1000000)⟩⟩, ⟨.polynomial 28, [109, 52, 87, 93, 103, 81, 26], ⟨26, true, (64419/500000)⟩⟩, ⟨.polynomial 29, [89, 53, 3, 82, 88, 56, 27], ⟨126, true, (99869/500000)⟩⟩, ⟨.polynomial 30, [1, 105, 89], ⟨24, true, (157419/500000)⟩⟩, ⟨.polynomial 31, [7, 96, 16], ⟨49, true, (38089/100000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (38089/100000)⟩, ⟨24, true, (157419/500000)⟩, ⟨126, true, (99869/500000)⟩, ⟨26, true, (64419/500000)⟩, ⟨467, true, (105317/1000000)⟩, ⟨178, true, (120173/1000000)⟩, ⟨146, true, (27679/200000)⟩, ⟨49, true, (157277/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨49, true, (38089/100000)⟩, ⟨24, true, (157419/500000)⟩, ⟨126, true, (99869/500000)⟩, ⟨26, true, (64419/500000)⟩, ⟨467, true, (105317/1000000)⟩, ⟨178, true, (120173/1000000)⟩, ⟨146, true, (27679/200000)⟩, ⟨47, true, (16379/100000)⟩, ⟨267, true, (160511/1000000)⟩, ⟨237, true, (13483/62500)⟩, ⟨67, true, (13683/125000)⟩, ⟨457, true, (94537/1000000)⟩, ⟨16, true, (12829/100000)⟩, ⟨689, true, (142173/1000000)⟩, ⟨36, true, (49777/500000)⟩, ⟨479, true, (1241/10000)⟩, ⟨589, true, (28203/250000)⟩, ⟨129, true, (112447/1000000)⟩, ⟨137, true, (162649/1000000)⟩, ⟨148, true, (72367/500000)⟩, ⟨489, true, (106437/1000000)⟩, ⟨234, true, (25849/250000)⟩, ⟨29, true, (21069/200000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨349, false, (154984162491/200000000000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨239, false, (729161/1000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨18, false, (372477/500000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (11239974767/15625000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489498964799/1000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨34, true, (9102609099/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 66, 68, 69, 70, 72, 73, 74, 75, 79, 81, 82, 84, 85, 88, 89, 91, 92, 93, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [12, 69, 44], ⟨18, true, (31429/100000)⟩⟩, ⟨.polynomial 33, [11, 69, 43], ⟨69, true, (36933/125000)⟩⟩, ⟨.polynomial 34, [11, 62, 54], ⟨239, true, (6277/15625)⟩⟩, ⟨.polynomial 35, [66, 11, 7], ⟨247, true, (89707/250000)⟩⟩, ⟨.polynomial 36, [12, 64, 46], ⟨269, true, (346511/1000000)⟩⟩, ⟨.polynomial 37, [23, 57, 48], ⟨139, true, (348649/1000000)⟩⟩, ⟨.polynomial 38, [17, 55, 53], ⟨145, true, (280537/1000000)⟩⟩, ⟨.polynomial 39, [56, 22, 50], ⟨149, true, (3101/10000)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (3101/10000)⟩, ⟨145, true, (280537/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨269, true, (346511/1000000)⟩, ⟨247, true, (89707/250000)⟩, ⟨239, true, (6277/15625)⟩, ⟨69, true, (36933/125000)⟩, ⟨18, true, (31429/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83, 49], ⟨248, true, (118523/1000000)⟩⟩, ⟨.polynomial 41, [83], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [51, 73, 86, 13, 32, 41], ⟨269, false, (290937/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [52, 74, 87, 14, 11, 73], ⟨469, true, (169889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [52, 69, 88, 26, 83, 30, 61], ⟨167, true, (25501/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 60, 84, 86, 88, 64, 32], ⟨478, true, (15969/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [49, 58, 83, 26, 21, 63, 0], ⟨467, true, (53911/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [48, 67, 75, 24, 94, 5, 85], ⟨17, true, (116723/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (116723/1000000)⟩, ⟨467, true, (53911/500000)⟩, ⟨478, true, (15969/125000)⟩, ⟨167, true, (25501/250000)⟩, ⟨469, true, (169889/1000000)⟩, ⟨269, false, (290937/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (118523/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 2,4, true⟩, [49, 68, 76, 25, 37, 47], ⟨247, false, (638737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [50, 69, 77, 26, 83, 45], ⟨278, false, (640063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [50, 24, 20, 81, 47, 41], ⟨169, false, (464277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [2, 4, 27, 82, 85, 75, 72], ⟨368, true, (120081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [51, 8, 15, 83, 21, 42], ⟨26, true, (2717/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [52, 9, 16, 84, 85, 38], ⟨126, true, (205759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [53, 10, 17, 85, 13, 81], ⟨268, true, (4827/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [54, 11, 18, 86, 54], ⟨469, false, (217829/500000)⟩⟩]
def state6 : List Endpoint := [⟨469, false, (217829/500000)⟩, ⟨268, true, (4827/40000)⟩, ⟨126, true, (205759/1000000)⟩, ⟨26, true, (2717/20000)⟩, ⟨368, true, (120081/1000000)⟩, ⟨169, false, (464277/1000000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨247, false, (638737/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [54, 68, 1, 2, 89, 17, 75], ⟨456, true, (70721/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [55, 69, 2, 3, 21, 74, 11], ⟨467, true, (32917/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [56, 70, 3, 4, 88, 18, 46], ⟨469, true, (202549/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [16, 69, 87, 35, 92, 2, 77], ⟨457, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [17, 70, 88, 36, 90, 1], ⟨479, true, (71647/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [18, 71, 89, 37, 88, 42], ⟨789, true, (33411/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 43, 25, 7, 109, 29, 100], ⟨16, true, (22577/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 78, 80, 3, 109, 108, 21], ⟨37, true, (64983/200000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (64983/200000)⟩, ⟨16, true, (22577/125000)⟩, ⟨789, true, (33411/250000)⟩, ⟨479, true, (71647/500000)⟩, ⟨457, true, (13047/100000)⟩, ⟨469, true, (202549/1000000)⟩, ⟨467, true, (32917/250000)⟩, ⟨456, true, (70721/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, true, (64983/200000)⟩, ⟨16, true, (22577/125000)⟩, ⟨789, true, (33411/250000)⟩, ⟨479, true, (71647/500000)⟩, ⟨469, true, (202549/1000000)⟩, ⟨467, true, (32917/250000)⟩, ⟨456, true, (70721/500000)⟩, ⟨469, false, (217829/500000)⟩, ⟨268, true, (4827/40000)⟩, ⟨26, true, (2717/20000)⟩, ⟨368, true, (120081/1000000)⟩, ⟨169, false, (464277/1000000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨17, true, (116723/1000000)⟩, ⟨167, true, (25501/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨145, true, (280537/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨269, true, (346511/1000000)⟩, ⟨239, true, (6277/15625)⟩, ⟨69, true, (36933/125000)⟩, ⟨178, true, (120173/1000000)⟩, ⟨47, true, (16379/100000)⟩, ⟨689, true, (142173/1000000)⟩, ⟨589, true, (28203/250000)⟩, ⟨129, true, (112447/1000000)⟩, ⟨137, true, (162649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨349, false, (154984162491/200000000000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨239, false, (729161/1000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨18, false, (372477/500000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (11239974767/15625000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489498964799/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 19, 22, 23, 25, 26, 27, 29, 30, 37, 39, 45, 48, 49, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [28, 48, 3, 54, 77, 1, 21], ⟨67, true, (76581/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [29, 49, 4, 55, 54, 50, 25], ⟨678, true, (50883/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 49, 50, 16, 19, 8, 57], ⟨457, true, (140269/1000000)⟩⟩, ⟨.polynomial 42, [79, 43], ⟨148, true, (41657/250000)⟩⟩, ⟨.polynomial 43, [13, 81, 71], ⟨24, true, (6437/20000)⟩⟩, ⟨.polynomial 0, [5, 76, 62], ⟨39, true, (102183/200000)⟩⟩, ⟨.polynomial 44, [29, 77, 9], ⟨49, true, (100021/250000)⟩⟩, ⟨.polynomial 45, [82, 20, 59], ⟨15, true, (302723/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (302723/1000000)⟩, ⟨49, true, (100021/250000)⟩, ⟨39, true, (102183/200000)⟩, ⟨24, true, (6437/20000)⟩, ⟨148, true, (41657/250000)⟩, ⟨457, true, (140269/1000000)⟩, ⟨678, true, (50883/500000)⟩, ⟨67, true, (76581/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [9, 80, 57], ⟨18, true, (45827/125000)⟩⟩, ⟨.polynomial 47, [8, 80, 56], ⟨69, true, (169581/500000)⟩⟩, ⟨.polynomial 48, [77, 75, 16], ⟨245, true, (163721/500000)⟩⟩, ⟨.polynomial 49, [47, 78, 15], ⟨269, false, (28981/50000)⟩⟩, ⟨.polynomial 50, [73, 71, 17], ⟨347, true, (79417/250000)⟩⟩, ⟨.polynomial 51, [72, 23, 11], ⟨378, true, (314847/1000000)⟩⟩, ⟨.polynomial 52, [24, 72, 38], ⟨389, true, (177627/500000)⟩⟩, ⟨.polynomial 53, [12, 69, 67], ⟨145, true, (326269/1000000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (326269/1000000)⟩, ⟨389, true, (177627/500000)⟩, ⟨378, true, (314847/1000000)⟩, ⟨347, true, (79417/250000)⟩, ⟨269, false, (28981/50000)⟩, ⟨245, true, (163721/500000)⟩, ⟨69, true, (169581/500000)⟩, ⟨18, true, (45827/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [70, 19, 64], ⟨149, true, (164647/500000)⟩⟩, ⟨.polynomial 54, [31, 65, 64], ⟨169, true, (72001/250000)⟩⟩, ⟨.polynomial 55, [40, 66, 20], ⟨189, true, (346817/1000000)⟩⟩, ⟨.polynomial 3, [14, 45, 98, 85, 56], ⟨29, true, (117271/1000000)⟩⟩, ⟨.polynomial 4, [89, 86, 40, 36, 53], ⟨234, true, (128153/1000000)⟩⟩, ⟨.polynomial 56, [36, 5, 13, 83, 51], ⟨14, true, (65779/250000)⟩⟩, ⟨.polynomial 57, [99, 41, 12, 89, 29], ⟨26, true, (14637/100000)⟩⟩, ⟨.polynomial 58, [99, 48, 93, 79, 64], ⟨489, true, (3439/31250)⟩⟩]
def state10 : List Endpoint := [⟨489, true, (3439/31250)⟩, ⟨26, true, (14637/100000)⟩, ⟨14, true, (65779/250000)⟩, ⟨234, true, (128153/1000000)⟩, ⟨29, true, (117271/1000000)⟩, ⟨189, true, (346817/1000000)⟩, ⟨169, true, (72001/250000)⟩, ⟨149, true, (164647/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [4, 7, 97, 90, 67], ⟨129, true, (12349/100000)⟩⟩, ⟨.polynomial 13, [99, 1, 95, 80, 68], ⟨589, true, (57009/500000)⟩⟩, ⟨.polynomial 59, [92, 73, 90, 30, 14], ⟨479, true, (143851/1000000)⟩⟩, ⟨.polynomial 15, [85, 22, 17, 6, 21, 94, 63], ⟨36, true, (69079/500000)⟩⟩, ⟨.polynomial 16, [77, 94, 9, 95, 10, 44, 65], ⟨689, true, (152427/1000000)⟩⟩, ⟨.polynomial 60, [20, 48, 10, 6, 102, 37, 68], ⟨126, true, (43329/200000)⟩⟩, ⟨.polynomial 17, [79, 96, 83, 5, 26, 49, 63], ⟨146, true, (38211/250000)⟩⟩, ⟨.polynomial 61, [26, 89, 98, 25, 108, 51, 62], ⟨26, true, (74077/500000)⟩⟩]
def state11 : List Endpoint := [⟨26, true, (74077/500000)⟩, ⟨146, true, (38211/250000)⟩, ⟨126, true, (43329/200000)⟩, ⟨689, true, (152427/1000000)⟩, ⟨36, true, (69079/500000)⟩, ⟨479, true, (143851/1000000)⟩, ⟨589, true, (57009/500000)⟩, ⟨129, true, (12349/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [89, 100, 96, 94, 52, 86, 60], ⟨237, true, (29701/125000)⟩⟩, ⟨.polynomial 22, [80, 101, 97, 2, 52, 87, 61], ⟨267, true, (44073/250000)⟩⟩, ⟨.polynomial 62, [103, 38, 19, 101, 54, 87, 67], ⟨346, true, (25491/250000)⟩⟩, ⟨.polynomial 23, [113, 89, 27, 22, 50, 32, 65], ⟨47, true, (217503/1000000)⟩⟩, ⟨.polynomial 25, [112, 18, 12, 37, 29, 85, 75], ⟨146, true, (157521/1000000)⟩⟩, ⟨.polynomial 26, [113, 85, 13, 50, 107, 91, 80], ⟨178, true, (123701/1000000)⟩⟩, ⟨.polynomial 30, [6, 115, 105], ⟨24, true, (167077/500000)⟩⟩, ⟨.polynomial 63, [11, 116, 4], ⟨34, true, (166561/500000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (166561/500000)⟩, ⟨24, true, (167077/500000)⟩, ⟨178, true, (123701/1000000)⟩, ⟨146, true, (157521/1000000)⟩, ⟨47, true, (217503/1000000)⟩, ⟨346, true, (25491/250000)⟩, ⟨267, true, (44073/250000)⟩, ⟨237, true, (29701/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨34, true, (166561/500000)⟩, ⟨24, true, (167077/500000)⟩, ⟨178, true, (123701/1000000)⟩, ⟨146, true, (157521/1000000)⟩, ⟨47, true, (217503/1000000)⟩, ⟨346, true, (25491/250000)⟩, ⟨267, true, (44073/250000)⟩, ⟨237, true, (29701/125000)⟩, ⟨126, true, (43329/200000)⟩, ⟨689, true, (152427/1000000)⟩, ⟨36, true, (69079/500000)⟩, ⟨479, true, (143851/1000000)⟩, ⟨589, true, (57009/500000)⟩, ⟨489, true, (3439/31250)⟩, ⟨14, true, (65779/250000)⟩, ⟨234, true, (128153/1000000)⟩, ⟨29, true, (117271/1000000)⟩, ⟨169, true, (72001/250000)⟩, ⟨145, true, (326269/1000000)⟩, ⟨378, true, (314847/1000000)⟩, ⟨269, false, (28981/50000)⟩, ⟨245, true, (163721/500000)⟩, ⟨69, true, (169581/500000)⟩, ⟨18, true, (45827/125000)⟩, ⟨15, true, (302723/1000000)⟩, ⟨148, true, (41657/250000)⟩, ⟨678, true, (50883/500000)⟩, ⟨469, true, (202549/1000000)⟩, ⟨467, true, (32917/250000)⟩, ⟨268, true, (4827/40000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨17, true, (116723/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨137, true, (162649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨239, false, (729161/1000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (11239974767/15625000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489498964799/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 24, 26, 28, 29, 30, 31, 32, 36, 38, 44, 45, 48, 52, 53, 56, 58, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [7, 68, 62], ⟨239, true, (52951/125000)⟩⟩, ⟨.polynomial 35, [72, 7, 29], ⟨247, true, (1253/3125)⟩⟩, ⟨.polynomial 64, [8, 31, 28], ⟨278, true, (398733/1000000)⟩⟩, ⟨.polynomial 36, [9, 71, 55], ⟨269, true, (90573/250000)⟩⟩, ⟨.polynomial 39, [63, 15, 57], ⟨149, true, (329851/1000000)⟩⟩, ⟨.polynomial 65, [22, 25], ⟨129, true, (15603/125000)⟩⟩, ⟨.polynomial 41, [30], ⟨13, true, (302723/1000000)⟩⟩, ⟨.polynomial 66, [25], ⟨134, false, (673731/1000000)⟩⟩]
def state13 : List Endpoint := [⟨134, false, (673731/1000000)⟩, ⟨13, true, (302723/1000000)⟩, ⟨129, true, (15603/125000)⟩, ⟨149, true, (329851/1000000)⟩, ⟨269, true, (90573/250000)⟩, ⟨278, true, (398733/1000000)⟩, ⟨247, true, (1253/3125)⟩, ⟨239, true, (52951/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [58, 13, 89, 18, 39, 42, 67], ⟨167, true, (52683/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 66, 40, 88, 89, 70, 34], ⟨478, true, (130953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,4, true⟩, [54, 72, 78, 17, 25, 52], ⟨247, false, (31779/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 14, 19, 82, 51, 46], ⟨169, false, (464153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [1, 40, 18, 83, 85, 77, 31], ⟨368, true, (125461/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [55, 40, 9, 84, 14, 29], ⟨26, true, (15079/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [56, 41, 10, 85, 46, 81], ⟨268, true, (30703/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [57, 42, 11, 86, 57], ⟨469, false, (419877/1000000)⟩⟩]
def state14 : List Endpoint := [⟨469, false, (419877/1000000)⟩, ⟨268, true, (30703/250000)⟩, ⟨26, true, (15079/100000)⟩, ⟨368, true, (125461/1000000)⟩, ⟨169, false, (464153/1000000)⟩, ⟨247, false, (31779/50000)⟩, ⟨478, true, (130953/1000000)⟩, ⟨167, true, (52683/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [57, 70, 1, 24, 37, 34, 77], ⟨456, true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [58, 71, 2, 25, 15, 76, 7], ⟨467, true, (68861/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [59, 72, 3, 26, 88, 13, 31], ⟨469, true, (41737/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [39, 71, 87, 25, 40, 2, 79], ⟨457, true, (140437/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [40, 72, 88, 26, 90, 1], ⟨479, true, (28967/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [41, 73, 89, 27, 88, 30], ⟨789, true, (135809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [52, 48, 7, 28, 92, 1, 35], ⟨469, true, (209567/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [62, 32, 19, 8, 106, 46, 100], ⟨16, true, (51567/250000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (51567/250000)⟩, ⟨469, true, (209567/1000000)⟩, ⟨789, true, (135809/1000000)⟩, ⟨479, true, (28967/200000)⟩, ⟨457, true, (140437/1000000)⟩, ⟨469, true, (41737/200000)⟩, ⟨467, true, (68861/500000)⟩, ⟨456, true, (4819/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 2, 92, 21, 107, 47, 101], ⟨17, true, (4883/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [64, 3, 93, 22, 57, 67], ⟨247, false, (316883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 83, 85, 6, 26, 108, 19], ⟨37, true, (43463/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [63, 84, 86, 7, 65, 19], ⟨347, false, (526437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 81, 7, 87, 109, 4, 50], ⟨67, true, (84167/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [64, 82, 8, 88, 87, 83, 38], ⟨678, true, (51797/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [18, 82, 83, 21, 48, 13, 90], ⟨457, true, (76001/500000)⟩⟩, ⟨.polynomial 43, [17, 112, 102], ⟨24, true, (33679/100000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (33679/100000)⟩, ⟨457, true, (76001/500000)⟩, ⟨678, true, (51797/500000)⟩, ⟨67, true, (84167/500000)⟩, ⟨347, false, (526437/1000000)⟩, ⟨37, true, (43463/125000)⟩, ⟨247, false, (316883/500000)⟩, ⟨17, true, (4883/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨24, true, (33679/100000)⟩, ⟨457, true, (76001/500000)⟩, ⟨678, true, (51797/500000)⟩, ⟨67, true, (84167/500000)⟩, ⟨347, false, (526437/1000000)⟩, ⟨37, true, (43463/125000)⟩, ⟨247, false, (316883/500000)⟩, ⟨17, true, (4883/40000)⟩, ⟨16, true, (51567/250000)⟩, ⟨469, true, (209567/1000000)⟩, ⟨789, true, (135809/1000000)⟩, ⟨479, true, (28967/200000)⟩, ⟨467, true, (68861/500000)⟩, ⟨456, true, (4819/31250)⟩, ⟨469, false, (419877/1000000)⟩, ⟨268, true, (30703/250000)⟩, ⟨368, true, (125461/1000000)⟩, ⟨167, true, (52683/500000)⟩, ⟨134, false, (673731/1000000)⟩, ⟨13, true, (302723/1000000)⟩, ⟨129, true, (15603/125000)⟩, ⟨269, true, (90573/250000)⟩, ⟨239, true, (52951/125000)⟩, ⟨178, true, (123701/1000000)⟩, ⟨47, true, (217503/1000000)⟩, ⟨346, true, (25491/250000)⟩, ⟨237, true, (29701/125000)⟩, ⟨689, true, (152427/1000000)⟩, ⟨589, true, (57009/500000)⟩, ⟨14, true, (65779/250000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489498964799/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 23, 24, 25, 26, 28, 31, 34, 36, 37, 39, 41, 44, 46, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [24, 71, 11], ⟨49, true, (227669/500000)⟩⟩, ⟨.polynomial 45, [76, 8, 54], ⟨15, true, (12323/40000)⟩⟩, ⟨.polynomial 46, [10, 74, 52], ⟨18, true, (98067/250000)⟩⟩, ⟨.polynomial 47, [6, 74, 51], ⟨69, true, (177167/500000)⟩⟩, ⟨.polynomial 48, [71, 69, 17], ⟨245, true, (21263/62500)⟩⟩, ⟨.polynomial 49, [45, 72, 14], ⟨269, false, (286301/500000)⟩⟩, ⟨.polynomial 50, [31, 66, 18], ⟨347, true, (166343/500000)⟩⟩, ⟨.polynomial 67, [32, 66, 16], ⟨349, true, (404531/1000000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (404531/1000000)⟩, ⟨347, true, (166343/500000)⟩, ⟨269, false, (286301/500000)⟩, ⟨245, true, (21263/62500)⟩, ⟨69, true, (177167/500000)⟩, ⟨18, true, (98067/250000)⟩, ⟨15, true, (12323/40000)⟩, ⟨49, true, (227669/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [68, 24, 10], ⟨378, true, (64411/200000)⟩⟩, ⟨.polynomial 52, [25, 68, 36], ⟨389, true, (46361/125000)⟩⟩, ⟨.polynomial 53, [11, 65, 63], ⟨145, true, (169001/500000)⟩⟩, ⟨.polynomial 1, [66, 22, 60], ⟨149, true, (66167/200000)⟩⟩, ⟨.polynomial 54, [29, 61, 60], ⟨169, true, (145683/500000)⟩⟩, ⟨.polynomial 55, [36, 62, 23], ⟨189, true, (35251/100000)⟩⟩, ⟨.polynomial 3, [14, 34, 93, 80, 55], ⟨29, true, (124079/1000000)⟩⟩, ⟨.polynomial 68, [44, 72, 91, 4, 61], ⟨148, true, (172133/1000000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (172133/1000000)⟩, ⟨29, true, (124079/1000000)⟩, ⟨189, true, (35251/100000)⟩, ⟨169, true, (145683/500000)⟩, ⟨149, true, (66167/200000)⟩, ⟨145, true, (169001/500000)⟩, ⟨389, true, (46361/125000)⟩, ⟨378, true, (64411/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [35, 5, 14, 78, 51], ⟨14, true, (139553/500000)⟩⟩, ⟨.polynomial 57, [94, 38, 13, 84, 31], ⟨26, true, (158727/1000000)⟩⟩, ⟨.polynomial 58, [94, 46, 88, 75, 61], ⟨489, true, (110433/1000000)⟩⟩, ⟨.polynomial 12, [4, 7, 92, 85, 64], ⟨129, true, (126403/1000000)⟩⟩, ⟨.polynomial 69, [5, 30, 90, 84, 57], ⟨79, true, (46501/500000)⟩⟩, ⟨.polynomial 13, [95, 2, 91, 77, 66], ⟨589, true, (57073/500000)⟩⟩, ⟨.polynomial 59, [88, 70, 86, 31, 16], ⟨479, true, (73377/500000)⟩⟩, ⟨.polynomial 70, [92, 19, 13, 5, 45, 95, 60], ⟨36, true, (29987/200000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (29987/200000)⟩, ⟨479, true, (73377/500000)⟩, ⟨589, true, (57073/500000)⟩, ⟨79, true, (46501/500000)⟩, ⟨129, true, (126403/1000000)⟩, ⟨489, true, (110433/1000000)⟩, ⟨26, true, (158727/1000000)⟩, ⟨14, true, (139553/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [21, 45, 10, 6, 97, 39, 66], ⟨126, true, (240103/1000000)⟩⟩, ⟨.polynomial 17, [75, 91, 79, 5, 9, 46, 62], ⟨146, true, (158437/1000000)⟩⟩, ⟨.polynomial 71, [26, 86, 93, 31, 103, 52, 30], ⟨26, true, (162897/1000000)⟩⟩, ⟨.polynomial 21, [85, 95, 91, 89, 49, 82, 60], ⟨237, true, (241509/1000000)⟩⟩, ⟨.polynomial 22, [76, 96, 92, 2, 49, 83, 61], ⟨267, true, (90051/500000)⟩⟩, ⟨.polynomial 62, [98, 38, 19, 96, 51, 83, 66], ⟨346, true, (13337/125000)⟩⟩, ⟨.polynomial 23, [108, 85, 28, 23, 49, 31, 65], ⟨47, true, (232967/1000000)⟩⟩, ⟨.polynomial 72, [31, 82, 97, 106, 16, 32, 76], ⟨257, true, (27467/200000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (27467/200000)⟩, ⟨47, true, (232967/1000000)⟩, ⟨346, true, (13337/125000)⟩, ⟨267, true, (90051/500000)⟩, ⟨237, true, (241509/1000000)⟩, ⟨26, true, (162897/1000000)⟩, ⟨146, true, (158437/1000000)⟩, ⟨126, true, (240103/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [108, 19, 13, 40, 31, 82, 74], ⟨146, true, (167813/1000000)⟩⟩, ⟨.polynomial 73, [33, 82, 99, 40, 18, 88, 78], ⟨127, true, (76363/500000)⟩⟩, ⟨.polynomial 26, [110, 83, 15, 41, 104, 89, 79], ⟨178, true, (62231/500000)⟩⟩, ⟨.polynomial 74, [23, 51, 67, 89, 27, 85, 53], ⟨689, true, (82787/500000)⟩⟩, ⟨.polynomial 30, [9, 113, 103], ⟨24, true, (348897/1000000)⟩⟩, ⟨.polynomial 63, [13, 114, 7], ⟨34, true, (349631/1000000)⟩⟩, ⟨.polynomial 75, [43, 17, 96], ⟨39, true, (266853/500000)⟩⟩, ⟨.polynomial 33, [42, 18, 87], ⟨69, true, (11073/31250)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (11073/31250)⟩, ⟨39, true, (266853/500000)⟩, ⟨34, true, (349631/1000000)⟩, ⟨24, true, (348897/1000000)⟩, ⟨689, true, (82787/500000)⟩, ⟨178, true, (62231/500000)⟩, ⟨127, true, (76363/500000)⟩, ⟨146, true, (167813/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨69, true, (11073/31250)⟩, ⟨39, true, (266853/500000)⟩, ⟨34, true, (349631/1000000)⟩, ⟨24, true, (348897/1000000)⟩, ⟨689, true, (82787/500000)⟩, ⟨178, true, (62231/500000)⟩, ⟨127, true, (76363/500000)⟩, ⟨146, true, (167813/1000000)⟩, ⟨257, true, (27467/200000)⟩, ⟨47, true, (232967/1000000)⟩, ⟨346, true, (13337/125000)⟩, ⟨267, true, (90051/500000)⟩, ⟨237, true, (241509/1000000)⟩, ⟨26, true, (162897/1000000)⟩, ⟨126, true, (240103/1000000)⟩, ⟨479, true, (73377/500000)⟩, ⟨589, true, (57073/500000)⟩, ⟨489, true, (110433/1000000)⟩, ⟨14, true, (139553/500000)⟩, ⟨148, true, (172133/1000000)⟩, ⟨29, true, (124079/1000000)⟩, ⟨169, true, (145683/500000)⟩, ⟨145, true, (169001/500000)⟩, ⟨378, true, (64411/200000)⟩, ⟨269, false, (286301/500000)⟩, ⟨245, true, (21263/62500)⟩, ⟨18, true, (98067/250000)⟩, ⟨15, true, (12323/40000)⟩, ⟨457, true, (76001/500000)⟩, ⟨678, true, (51797/500000)⟩, ⟨247, false, (316883/500000)⟩, ⟨17, true, (4883/40000)⟩, ⟨469, true, (209567/1000000)⟩, ⟨467, true, (68861/500000)⟩, ⟨268, true, (30703/250000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 21, 23, 24, 25, 27, 29, 31, 34, 35, 37, 38, 41, 42, 46, 47, 49, 52, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [12, 69, 63], ⟨239, true, (427509/1000000)⟩⟩, ⟨.polynomial 76, [73, 15, 8], ⟨124, true, (125229/250000)⟩⟩, ⟨.polynomial 35, [74, 13, 35], ⟨247, true, (51353/125000)⟩⟩, ⟨.polynomial 77, [11, 72, 59], ⟨259, true, (64667/200000)⟩⟩, ⟨.polynomial 64, [15, 38, 33], ⟨278, true, (101627/250000)⟩⟩, ⟨.polynomial 36, [16, 74, 58], ⟨269, true, (183051/500000)⟩⟩, ⟨.polynomial 39, [66, 21, 60], ⟨149, true, (166377/500000)⟩⟩, ⟨.polynomial 65, [28, 31], ⟨129, true, (3207/25000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (3207/25000)⟩, ⟨149, true, (166377/500000)⟩, ⟨269, true, (183051/500000)⟩, ⟨278, true, (101627/250000)⟩, ⟨259, true, (64667/200000)⟩, ⟨247, true, (51353/125000)⟩, ⟨124, true, (125229/250000)⟩, ⟨239, true, (427509/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 41, [35], ⟨13, true, (12323/40000)⟩⟩, ⟨.polynomial 66, [31], ⟨134, false, (330999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [62, 82, 89, 23, 41, 16, 70], ⟨167, true, (21407/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [60, 69, 42, 88, 89, 73, 30], ⟨478, true, (65879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 16, 12, 87, 94, 85, 11], ⟨236, true, (25731/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 20, 27, 85, 56, 51], ⟨169, false, (232043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 47, 25, 86, 87, 80, 37], ⟨368, true, (126611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [60, 47, 9, 87, 51, 83], ⟨268, true, (1927/15625)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (1927/15625)⟩, ⟨368, true, (126611/1000000)⟩, ⟨169, false, (232043/500000)⟩, ⟨236, true, (25731/200000)⟩, ⟨478, true, (65879/500000)⟩, ⟨167, true, (21407/200000)⟩, ⟨134, false, (330999/500000)⟩, ⟨13, true, (12323/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 71, 0, 30, 41, 38, 78], ⟨456, true, (3151/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [61, 72, 1, 31, 14, 77, 5], ⟨467, true, (2803/20000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [42, 71, 87, 29, 21, 97, 68], ⟨47, false, (61529/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [43, 72, 88, 30, 87, 23], ⟨789, true, (17451/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [55, 49, 4, 31, 91, 35, 37], ⟨469, true, (211881/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [63, 25, 15, 5, 102, 47, 97], ⟨16, true, (21819/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [64, 2, 91, 17, 103, 48, 98], ⟨17, true, (124801/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [65, 3, 92, 18, 43, 97], ⟨79, true, (93541/1000000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (93541/1000000)⟩, ⟨17, true, (124801/1000000)⟩, ⟨16, true, (21819/100000)⟩, ⟨469, true, (211881/1000000)⟩, ⟨789, true, (17451/125000)⟩, ⟨47, false, (61529/125000)⟩, ⟨467, true, (2803/20000)⟩, ⟨456, true, (3151/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [66, 4, 93, 19, 60, 69], ⟨247, false, (629967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [64, 83, 85, 53, 66, 15], ⟨347, false, (129653/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [64, 80, 41, 86, 28, 17, 27], ⟨37, true, (88927/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [65, 81, 42, 87, 106, 5, 27], ⟨67, true, (174809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 82, 43, 88, 87, 83, 32], ⟨678, true, (52969/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 82, 83, 18, 51, 12, 90], ⟨457, true, (19379/125000)⟩⟩, ⟨.polynomial 44, [39, 6, 45], ⟨49, true, (236631/500000)⟩⟩, ⟨.polynomial 45, [108, 8, 89], ⟨15, true, (310801/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (310801/1000000)⟩, ⟨49, true, (236631/500000)⟩, ⟨457, true, (19379/125000)⟩, ⟨678, true, (52969/500000)⟩, ⟨67, true, (174809/1000000)⟩, ⟨37, true, (88927/250000)⟩, ⟨347, false, (129653/250000)⟩, ⟨247, false, (629967/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [10, 107, 87], ⟨18, true, (40419/100000)⟩⟩, ⟨.polynomial 47, [5, 9, 86], ⟨69, true, (7227/20000)⟩⟩, ⟨.polynomial 48, [106, 104, 17], ⟨245, true, (6871/20000)⟩⟩, ⟨.polynomial 78, [107, 46, 17], ⟨247, true, (103313/250000)⟩⟩, ⟨.polynomial 49, [81, 108, 15], ⟨269, false, (35643/62500)⟩⟩, ⟨.polynomial 50, [47, 102, 19], ⟨347, true, (169923/500000)⟩⟩, ⟨.polynomial 67, [48, 102, 17], ⟨349, true, (411577/1000000)⟩⟩, ⟨.polynomial 51, [104, 24, 10], ⟨378, true, (325549/1000000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (325549/1000000)⟩, ⟨349, true, (411577/1000000)⟩, ⟨347, true, (169923/500000)⟩, ⟨269, false, (35643/62500)⟩, ⟨247, true, (103313/250000)⟩, ⟨245, true, (6871/20000)⟩, ⟨69, true, (7227/20000)⟩, ⟨18, true, (40419/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [25, 104, 44], ⟨389, true, (77037/200000)⟩⟩, ⟨.polynomial 53, [11, 101, 99], ⟨145, true, (42629/125000)⟩⟩, ⟨.polynomial 54, [31, 96, 95], ⟨169, true, (58607/200000)⟩⟩, ⟨.polynomial 55, [48, 97, 23], ⟨189, true, (35707/100000)⟩⟩, ⟨.polynomial 3, [47, 36, 125, 115, 90], ⟨29, true, (63621/500000)⟩⟩, ⟨.polynomial 68, [63, 107, 123, 3, 96], ⟨148, true, (87757/500000)⟩⟩, ⟨.polynomial 56, [37, 4, 14, 113, 86], ⟨14, true, (283727/1000000)⟩⟩, ⟨.polynomial 58, [125, 63, 121, 109, 95], ⟨489, true, (55237/500000)⟩⟩]
def state27 : List Endpoint := [⟨489, true, (55237/500000)⟩, ⟨14, true, (283727/1000000)⟩, ⟨148, true, (87757/500000)⟩, ⟨29, true, (63621/500000)⟩, ⟨189, true, (35707/100000)⟩, ⟨169, true, (58607/200000)⟩, ⟨145, true, (42629/125000)⟩, ⟨389, true, (77037/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨489, true, (55237/500000)⟩, ⟨14, true, (283727/1000000)⟩, ⟨148, true, (87757/500000)⟩, ⟨29, true, (63621/500000)⟩, ⟨189, true, (35707/100000)⟩, ⟨169, true, (58607/200000)⟩, ⟨145, true, (42629/125000)⟩, ⟨389, true, (77037/200000)⟩, ⟨378, true, (325549/1000000)⟩, ⟨349, true, (411577/1000000)⟩, ⟨347, true, (169923/500000)⟩, ⟨269, false, (35643/62500)⟩, ⟨247, true, (103313/250000)⟩, ⟨245, true, (6871/20000)⟩, ⟨69, true, (7227/20000)⟩, ⟨18, true, (40419/100000)⟩, ⟨15, true, (310801/1000000)⟩, ⟨49, true, (236631/500000)⟩, ⟨457, true, (19379/125000)⟩, ⟨678, true, (52969/500000)⟩, ⟨67, true, (174809/1000000)⟩, ⟨37, true, (88927/250000)⟩, ⟨347, false, (129653/250000)⟩, ⟨247, false, (629967/1000000)⟩, ⟨17, true, (124801/1000000)⟩, ⟨16, true, (21819/100000)⟩, ⟨469, true, (211881/1000000)⟩, ⟨789, true, (17451/125000)⟩, ⟨47, false, (61529/125000)⟩, ⟨467, true, (2803/20000)⟩, ⟨268, true, (1927/15625)⟩, ⟨368, true, (126611/1000000)⟩, ⟨236, true, (25731/200000)⟩, ⟨478, true, (65879/500000)⟩, ⟨134, false, (330999/500000)⟩, ⟨13, true, (12323/40000)⟩, ⟨149, true, (166377/500000)⟩, ⟨269, true, (183051/500000)⟩, ⟨259, true, (64667/200000)⟩, ⟨124, true, (125229/250000)⟩, ⟨239, true, (427509/1000000)⟩, ⟨24, true, (348897/1000000)⟩, ⟨146, true, (167813/1000000)⟩, ⟨267, true, (90051/500000)⟩, ⟨237, true, (241509/1000000)⟩, ⟨26, true, (162897/1000000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44, 46, 47, 51, 55, 59, 60, 61, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 69, [3, 27, 85, 80, 53], ⟨79, true, (18809/200000)⟩⟩, ⟨.polynomial 79, [39, 1, 80, 73, 57], ⟨589, true, (114563/1000000)⟩⟩, ⟨.polynomial 59, [84, 66, 82, 28, 13], ⟨479, true, (73863/500000)⟩⟩, ⟨.polynomial 70, [87, 17, 10, 48, 43, 89, 56], ⟨36, true, (155523/1000000)⟩⟩, ⟨.polynomial 60, [19, 41, 8, 49, 91, 34, 62], ⟨126, true, (24941/100000)⟩⟩, ⟨.polynomial 80, [38, 37, 13, 88, 82, 48, 27], ⟨268, true, (123361/1000000)⟩⟩, ⟨.polynomial 71, [47, 82, 89, 27, 96, 50, 28], ⟨26, true, (169661/1000000)⟩⟩, ⟨.polynomial 21, [81, 46, 87, 85, 47, 78, 56], ⟨237, true, (3053/12500)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (3053/12500)⟩, ⟨26, true, (169661/1000000)⟩, ⟨268, true, (123361/1000000)⟩, ⟨126, true, (24941/100000)⟩, ⟨36, true, (155523/1000000)⟩, ⟨479, true, (73863/500000)⟩, ⟨589, true, (114563/1000000)⟩, ⟨79, true, (18809/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [72, 47, 88, 50, 45, 79, 57], ⟨267, true, (184489/1000000)⟩⟩, ⟨.polynomial 62, [93, 35, 16, 92, 49, 79, 62], ⟨346, true, (27219/250000)⟩⟩, ⟨.polynomial 81, [102, 7, 97, 22, 13, 81, 38], ⟨129, true, (130029/1000000)⟩⟩, ⟨.polynomial 23, [102, 82, 27, 21, 46, 29, 62], ⟨47, true, (238681/1000000)⟩⟩, ⟨.polynomial 72, [53, 79, 94, 100, 15, 30, 73], ⟨257, true, (3493/25000)⟩⟩, ⟨.polynomial 25, [102, 18, 13, 38, 30, 79, 71], ⟨146, true, (2684/15625)⟩⟩, ⟨.polynomial 73, [55, 79, 96, 38, 17, 85, 75], ⟨127, true, (156691/1000000)⟩⟩, ⟨.polynomial 26, [104, 80, 15, 39, 100, 86, 76], ⟨178, true, (31207/250000)⟩⟩]
def state29 : List Endpoint := [⟨178, true, (31207/250000)⟩, ⟨127, true, (156691/1000000)⟩, ⟨146, true, (2684/15625)⟩, ⟨257, true, (3493/25000)⟩, ⟨47, true, (238681/1000000)⟩, ⟨129, true, (130029/1000000)⟩, ⟨346, true, (27219/250000)⟩, ⟨267, true, (184489/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 74, [52, 47, 64, 86, 25, 82, 50], ⟨689, true, (4261/25000)⟩⟩, ⟨.polynomial 30, [10, 107, 100], ⟨24, true, (355661/1000000)⟩⟩, ⟨.polynomial 63, [14, 108, 8], ⟨34, true, (357399/1000000)⟩⟩, ⟨.polynomial 75, [40, 18, 93], ⟨39, true, (542753/1000000)⟩⟩, ⟨.polynomial 33, [40, 19, 84], ⟨69, true, (180927/500000)⟩⟩, ⟨.polynomial 34, [13, 101, 95], ⟨239, true, (2689/6250)⟩⟩, ⟨.polynomial 76, [105, 17, 8], ⟨124, true, (257093/500000)⟩⟩, ⟨.polynomial 35, [106, 14, 52], ⟨247, true, (417639/1000000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (417639/1000000)⟩, ⟨124, true, (257093/500000)⟩, ⟨239, true, (2689/6250)⟩, ⟨69, true, (180927/500000)⟩, ⟨39, true, (542753/1000000)⟩, ⟨34, true, (357399/1000000)⟩, ⟨24, true, (355661/1000000)⟩, ⟨689, true, (4261/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨247, true, (417639/1000000)⟩, ⟨124, true, (257093/500000)⟩, ⟨239, true, (2689/6250)⟩, ⟨69, true, (180927/500000)⟩, ⟨39, true, (542753/1000000)⟩, ⟨34, true, (357399/1000000)⟩, ⟨24, true, (355661/1000000)⟩, ⟨689, true, (4261/25000)⟩, ⟨178, true, (31207/250000)⟩, ⟨127, true, (156691/1000000)⟩, ⟨146, true, (2684/15625)⟩, ⟨257, true, (3493/25000)⟩, ⟨47, true, (238681/1000000)⟩, ⟨129, true, (130029/1000000)⟩, ⟨346, true, (27219/250000)⟩, ⟨267, true, (184489/1000000)⟩, ⟨237, true, (3053/12500)⟩, ⟨26, true, (169661/1000000)⟩, ⟨268, true, (123361/1000000)⟩, ⟨126, true, (24941/100000)⟩, ⟨479, true, (73863/500000)⟩, ⟨589, true, (114563/1000000)⟩, ⟨489, true, (55237/500000)⟩, ⟨14, true, (283727/1000000)⟩, ⟨148, true, (87757/500000)⟩, ⟨29, true, (63621/500000)⟩, ⟨145, true, (42629/125000)⟩, ⟨378, true, (325549/1000000)⟩, ⟨269, false, (35643/62500)⟩, ⟨245, true, (6871/20000)⟩, ⟨18, true, (40419/100000)⟩, ⟨15, true, (310801/1000000)⟩, ⟨457, true, (19379/125000)⟩, ⟨678, true, (52969/500000)⟩, ⟨247, false, (629967/1000000)⟩, ⟨17, true, (124801/1000000)⟩, ⟨469, true, (211881/1000000)⟩, ⟨467, true, (2803/20000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 30, 32, 35, 37, 39, 40, 42, 43, 47, 48, 50, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 77, [11, 72, 59], ⟨259, true, (8143/25000)⟩⟩, ⟨.polynomial 64, [16, 19, 34], ⟨278, true, (103447/250000)⟩⟩, ⟨.polynomial 36, [17, 74, 58], ⟨269, true, (370489/1000000)⟩⟩, ⟨.polynomial 39, [66, 23, 60], ⟨149, true, (166863/500000)⟩⟩, ⟨.polynomial 41, [35], ⟨13, true, (310801/1000000)⟩⟩, ⟨.polynomial 66, [31], ⟨134, false, (82371/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [61, 81, 88, 23, 41, 15, 69], ⟨167, true, (27023/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 68, 42, 87, 88, 72, 31], ⟨478, true, (33063/250000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (33063/250000)⟩, ⟨167, true, (27023/250000)⟩, ⟨134, false, (82371/125000)⟩, ⟨13, true, (310801/1000000)⟩, ⟨149, true, (166863/500000)⟩, ⟨269, true, (370489/1000000)⟩, ⟨278, true, (103447/250000)⟩, ⟨259, true, (8143/25000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 15, 11, 86, 93, 84, 10], ⟨236, true, (64473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [58, 19, 28, 84, 55, 50], ⟨169, false, (464061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 47, 25, 85, 86, 79, 37], ⟨368, true, (12733/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [59, 47, 8, 86, 50, 82], ⟨268, true, (61961/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [59, 70, 0, 31, 41, 38, 77], ⟨456, true, (158559/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [60, 71, 1, 32, 13, 76, 5], ⟨467, true, (70753/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [42, 70, 86, 29, 20, 96, 67], ⟨47, false, (489737/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [43, 71, 87, 30, 86, 22], ⟨789, true, (17621/125000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (17621/125000)⟩, ⟨47, false, (489737/1000000)⟩, ⟨467, true, (70753/500000)⟩, ⟨456, true, (158559/1000000)⟩, ⟨268, true, (61961/500000)⟩, ⟨368, true, (12733/100000)⟩, ⟨169, false, (464061/1000000)⟩, ⟨236, true, (64473/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [54, 49, 4, 31, 90, 36, 38], ⟨469, true, (107133/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [62, 24, 14, 5, 101, 47, 96], ⟨16, true, (224737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 2, 90, 16, 102, 48, 97], ⟨17, true, (31517/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [64, 3, 91, 17, 44, 96], ⟨79, true, (94243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [65, 4, 92, 18, 59, 68], ⟨247, false, (628607/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [63, 82, 84, 53, 65, 15], ⟨347, false, (516591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [63, 79, 42, 85, 27, 17, 26], ⟨37, true, (18023/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 80, 43, 86, 105, 5, 26], ⟨67, true, (178237/1000000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (178237/1000000)⟩, ⟨37, true, (18023/50000)⟩, ⟨347, false, (516591/1000000)⟩, ⟨247, false, (628607/1000000)⟩, ⟨79, true, (94243/1000000)⟩, ⟨17, true, (31517/250000)⟩, ⟨16, true, (224737/1000000)⟩, ⟨469, true, (107133/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 81, 44, 87, 86, 82, 31], ⟨678, true, (21361/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 81, 82, 18, 51, 12, 89], ⟨457, true, (31169/200000)⟩⟩, ⟨.polynomial 0, [3, 6, 92], ⟨39, true, (547703/1000000)⟩⟩, ⟨.polynomial 44, [39, 7, 47], ⟨49, true, (9613/20000)⟩⟩, ⟨.polynomial 45, [108, 9, 89], ⟨15, true, (78017/250000)⟩⟩, ⟨.polynomial 46, [11, 107, 87], ⟨18, true, (410737/1000000)⟩⟩, ⟨.polynomial 47, [6, 10, 86], ⟨69, true, (9137/25000)⟩⟩, ⟨.polynomial 48, [106, 104, 18], ⟨245, true, (344559/1000000)⟩⟩]
def state34 : List Endpoint := [⟨245, true, (344559/1000000)⟩, ⟨69, true, (9137/25000)⟩, ⟨18, true, (410737/1000000)⟩, ⟨15, true, (78017/250000)⟩, ⟨49, true, (9613/20000)⟩, ⟨39, true, (547703/1000000)⟩, ⟨457, true, (31169/200000)⟩, ⟨678, true, (21361/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 78, [107, 47, 18], ⟨247, true, (83799/200000)⟩⟩, ⟨.polynomial 49, [81, 108, 16], ⟨269, false, (567903/1000000)⟩⟩, ⟨.polynomial 50, [48, 102, 20], ⟨347, true, (171691/500000)⟩⟩, ⟨.polynomial 67, [49, 102, 18], ⟨349, true, (208071/500000)⟩⟩, ⟨.polynomial 51, [104, 25, 11], ⟨378, true, (65427/200000)⟩⟩, ⟨.polynomial 52, [26, 104, 44], ⟨389, true, (39077/100000)⟩⟩, ⟨.polynomial 53, [12, 101, 99], ⟨145, true, (68369/200000)⟩⟩, ⟨.polynomial 54, [32, 96, 95], ⟨169, true, (73523/250000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (73523/250000)⟩, ⟨145, true, (68369/200000)⟩, ⟨389, true, (39077/100000)⟩, ⟨378, true, (65427/200000)⟩, ⟨349, true, (208071/500000)⟩, ⟨347, true, (171691/500000)⟩, ⟨269, false, (567903/1000000)⟩, ⟨247, true, (83799/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [48, 97, 24], ⟨189, true, (89699/250000)⟩⟩, ⟨.polynomial 3, [47, 54, 125, 115, 90], ⟨29, true, (128977/1000000)⟩⟩, ⟨.polynomial 68, [65, 107, 123, 3, 96], ⟨148, true, (35293/200000)⟩⟩, ⟨.polynomial 56, [38, 4, 14, 113, 86], ⟨14, true, (285767/1000000)⟩⟩, ⟨.polynomial 58, [125, 65, 121, 109, 95], ⟨489, true, (6913/62500)⟩⟩, ⟨.polynomial 69, [3, 29, 122, 117, 90], ⟨79, true, (94523/1000000)⟩⟩, ⟨.polynomial 79, [45, 1, 117, 110, 94], ⟨589, true, (57457/500000)⟩⟩, ⟨.polynomial 59, [121, 103, 119, 30, 13], ⟨479, true, (148737/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (148737/1000000)⟩, ⟨589, true, (57457/500000)⟩, ⟨79, true, (94523/1000000)⟩, ⟨489, true, (6913/62500)⟩, ⟨14, true, (285767/1000000)⟩, ⟨148, true, (35293/200000)⟩, ⟨29, true, (128977/1000000)⟩, ⟨189, true, (89699/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨479, true, (148737/1000000)⟩, ⟨589, true, (57457/500000)⟩, ⟨79, true, (94523/1000000)⟩, ⟨489, true, (6913/62500)⟩, ⟨14, true, (285767/1000000)⟩, ⟨148, true, (35293/200000)⟩, ⟨29, true, (128977/1000000)⟩, ⟨189, true, (89699/250000)⟩, ⟨169, true, (73523/250000)⟩, ⟨145, true, (68369/200000)⟩, ⟨389, true, (39077/100000)⟩, ⟨378, true, (65427/200000)⟩, ⟨349, true, (208071/500000)⟩, ⟨347, true, (171691/500000)⟩, ⟨269, false, (567903/1000000)⟩, ⟨247, true, (83799/200000)⟩, ⟨245, true, (344559/1000000)⟩, ⟨69, true, (9137/25000)⟩, ⟨18, true, (410737/1000000)⟩, ⟨15, true, (78017/250000)⟩, ⟨49, true, (9613/20000)⟩, ⟨39, true, (547703/1000000)⟩, ⟨457, true, (31169/200000)⟩, ⟨678, true, (21361/200000)⟩, ⟨67, true, (178237/1000000)⟩, ⟨37, true, (18023/50000)⟩, ⟨347, false, (516591/1000000)⟩, ⟨247, false, (628607/1000000)⟩, ⟨17, true, (31517/250000)⟩, ⟨16, true, (224737/1000000)⟩, ⟨469, true, (107133/500000)⟩, ⟨47, false, (489737/1000000)⟩, ⟨467, true, (70753/500000)⟩, ⟨268, true, (61961/500000)⟩, ⟨368, true, (12733/100000)⟩, ⟨236, true, (64473/500000)⟩, ⟨478, true, (33063/250000)⟩, ⟨134, false, (82371/125000)⟩, ⟨13, true, (310801/1000000)⟩, ⟨149, true, (166863/500000)⟩, ⟨269, true, (370489/1000000)⟩, ⟨124, true, (257093/500000)⟩, ⟨239, true, (2689/6250)⟩, ⟨34, true, (357399/1000000)⟩, ⟨24, true, (355661/1000000)⟩, ⟨146, true, (2684/15625)⟩, ⟨267, true, (184489/1000000)⟩, ⟨237, true, (3053/12500)⟩, ⟨26, true, (169661/1000000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨139, true, (348649/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43, 44, 45, 49, 50, 53, 54, 58, 63, 64, 65, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [87, 17, 10, 48, 42, 89, 56], ⟨36, true, (20039/125000)⟩⟩, ⟨.polynomial 60, [19, 41, 8, 49, 91, 34, 62], ⟨126, true, (25739/100000)⟩⟩, ⟨.polynomial 80, [38, 37, 13, 88, 82, 48, 28], ⟨268, true, (125117/1000000)⟩⟩, ⟨.polynomial 71, [47, 82, 89, 28, 96, 50, 29], ⟨26, true, (17289/100000)⟩⟩, ⟨.polynomial 21, [81, 45, 87, 85, 46, 78, 56], ⟨237, true, (61773/250000)⟩⟩, ⟨.polynomial 22, [72, 46, 88, 50, 45, 79, 57], ⟨267, true, (188343/1000000)⟩⟩, ⟨.polynomial 62, [93, 36, 16, 92, 48, 79, 62], ⟨346, true, (110013/1000000)⟩⟩, ⟨.polynomial 81, [102, 7, 97, 22, 13, 81, 38], ⟨129, true, (132303/1000000)⟩⟩]
def state37 : List Endpoint := [⟨129, true, (132303/1000000)⟩, ⟨346, true, (110013/1000000)⟩, ⟨267, true, (188343/1000000)⟩, ⟨237, true, (61773/250000)⟩, ⟨26, true, (17289/100000)⟩, ⟨268, true, (125117/1000000)⟩, ⟨126, true, (25739/100000)⟩, ⟨36, true, (20039/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 23, [102, 82, 27, 21, 46, 30, 62], ⟨47, true, (60317/250000)⟩⟩, ⟨.polynomial 72, [53, 79, 94, 100, 15, 31, 73], ⟨257, true, (140921/1000000)⟩⟩, ⟨.polynomial 25, [102, 18, 13, 39, 30, 79, 71], ⟨146, true, (34753/200000)⟩⟩, ⟨.polynomial 73, [55, 79, 96, 39, 17, 85, 75], ⟨127, true, (15869/100000)⟩⟩, ⟨.polynomial 82, [55, 80, 24, 40, 33, 86, 76], ⟨137, true, (163567/1000000)⟩⟩, ⟨.polynomial 26, [105, 81, 16, 41, 101, 87, 77], ⟨178, true, (15627/125000)⟩⟩, ⟨.polynomial 74, [53, 48, 65, 87, 26, 83, 51], ⟨689, true, (172419/1000000)⟩⟩, ⟨.polynomial 30, [11, 108, 101], ⟨24, true, (35889/100000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (35889/100000)⟩, ⟨689, true, (172419/1000000)⟩, ⟨178, true, (15627/125000)⟩, ⟨137, true, (163567/1000000)⟩, ⟨127, true, (15869/100000)⟩, ⟨146, true, (34753/200000)⟩, ⟨257, true, (140921/1000000)⟩, ⟨47, true, (60317/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 63, [15, 109, 9], ⟨34, true, (14533/40000)⟩⟩, ⟨.polynomial 75, [42, 19, 94], ⟨39, true, (547983/1000000)⟩⟩, ⟨.polynomial 33, [42, 20, 85], ⟨69, true, (1143/3125)⟩⟩, ⟨.polynomial 34, [14, 102, 96], ⟨239, true, (108273/250000)⟩⟩, ⟨.polynomial 76, [106, 18, 9], ⟨124, true, (104831/200000)⟩⟩, ⟨.polynomial 35, [107, 15, 53], ⟨247, true, (422849/1000000)⟩⟩, ⟨.polynomial 77, [12, 105, 92], ⟨259, true, (326921/1000000)⟩⟩, ⟨.polynomial 64, [17, 20, 46], ⟨278, true, (84053/200000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (84053/200000)⟩, ⟨259, true, (326921/1000000)⟩, ⟨247, true, (422849/1000000)⟩, ⟨124, true, (104831/200000)⟩, ⟨239, true, (108273/250000)⟩, ⟨69, true, (1143/3125)⟩, ⟨39, true, (547983/1000000)⟩, ⟨34, true, (14533/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨278, true, (84053/200000)⟩, ⟨259, true, (326921/1000000)⟩, ⟨247, true, (422849/1000000)⟩, ⟨124, true, (104831/200000)⟩, ⟨239, true, (108273/250000)⟩, ⟨69, true, (1143/3125)⟩, ⟨39, true, (547983/1000000)⟩, ⟨34, true, (14533/40000)⟩, ⟨24, true, (35889/100000)⟩, ⟨689, true, (172419/1000000)⟩, ⟨178, true, (15627/125000)⟩, ⟨137, true, (163567/1000000)⟩, ⟨127, true, (15869/100000)⟩, ⟨146, true, (34753/200000)⟩, ⟨47, true, (60317/250000)⟩, ⟨129, true, (132303/1000000)⟩, ⟨346, true, (110013/1000000)⟩, ⟨267, true, (188343/1000000)⟩, ⟨237, true, (61773/250000)⟩, ⟨26, true, (17289/100000)⟩, ⟨268, true, (125117/1000000)⟩, ⟨126, true, (25739/100000)⟩, ⟨479, true, (148737/1000000)⟩, ⟨589, true, (57457/500000)⟩, ⟨489, true, (6913/62500)⟩, ⟨14, true, (285767/1000000)⟩, ⟨148, true, (35293/200000)⟩, ⟨29, true, (128977/1000000)⟩, ⟨145, true, (68369/200000)⟩, ⟨378, true, (65427/200000)⟩, ⟨269, false, (567903/1000000)⟩, ⟨245, true, (344559/1000000)⟩, ⟨18, true, (410737/1000000)⟩, ⟨15, true, (78017/250000)⟩, ⟨457, true, (31169/200000)⟩, ⟨678, true, (21361/200000)⟩, ⟨247, false, (628607/1000000)⟩, ⟨17, true, (31517/250000)⟩, ⟨467, true, (70753/500000)⟩, ⟨278, false, (640063/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 33, 35, 38, 40, 42, 43, 46, 47, 51, 52, 56, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 36, [17, 72, 56], ⟨269, true, (374343/1000000)⟩⟩, ⟨.polynomial 37, [12, 67, 58], ⟨139, true, (349567/1000000)⟩⟩, ⟨.polynomial 39, [65, 24, 59], ⟨149, true, (334737/1000000)⟩⟩, ⟨.polynomial 41, [36], ⟨13, true, (78017/250000)⟩⟩, ⟨.polynomial 66, [32], ⟨134, false, (131631/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [60, 80, 87, 24, 42, 17, 68], ⟨167, true, (1697/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [58, 67, 43, 86, 87, 71, 32], ⟨478, true, (132391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 16, 12, 85, 92, 83, 11], ⟨236, true, (517/4000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (517/4000)⟩, ⟨478, true, (132391/1000000)⟩, ⟨167, true, (1697/15625)⟩, ⟨134, false, (131631/200000)⟩, ⟨13, true, (78017/250000)⟩, ⟨149, true, (334737/1000000)⟩, ⟨139, true, (349567/1000000)⟩, ⟨269, true, (374343/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 21, 29, 83, 54, 49], ⟨169, false, (29003/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 47, 26, 84, 85, 78, 38], ⟨368, true, (127639/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [57, 68, 30, 31, 41, 38, 75], ⟨456, true, (39789/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [58, 69, 31, 32, 13, 74, 4], ⟨467, true, (142517/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [42, 68, 84, 29, 20, 94, 65], ⟨47, false, (487757/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [43, 69, 85, 30, 84, 22], ⟨789, true, (28377/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [53, 49, 34, 31, 88, 36, 38], ⟨469, true, (215409/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [60, 24, 14, 35, 99, 47, 94], ⟨16, true, (57227/250000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (57227/250000)⟩, ⟨469, true, (215409/1000000)⟩, ⟨789, true, (28377/200000)⟩, ⟨47, false, (487757/1000000)⟩, ⟨467, true, (142517/1000000)⟩, ⟨456, true, (39789/250000)⟩, ⟨368, true, (127639/1000000)⟩, ⟨169, false, (29003/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [61, 2, 88, 16, 100, 48, 95], ⟨17, true, (31691/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [62, 3, 89, 17, 44, 94], ⟨79, true, (47329/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [63, 4, 90, 18, 58, 66], ⟨247, false, (62769/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 80, 82, 53, 63, 14], ⟨347, false, (516049/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [61, 77, 42, 83, 27, 16, 26], ⟨37, true, (5676/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 78, 43, 84, 103, 5, 26], ⟨67, true, (90189/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 79, 44, 85, 84, 80, 31], ⟨678, true, (53579/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 79, 80, 17, 51, 12, 87], ⟨457, true, (156129/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (156129/1000000)⟩, ⟨678, true, (53579/500000)⟩, ⟨67, true, (90189/500000)⟩, ⟨37, true, (5676/15625)⟩, ⟨347, false, (516049/1000000)⟩, ⟨247, false, (62769/100000)⟩, ⟨79, true, (47329/500000)⟩, ⟨17, true, (31691/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [3, 6, 90], ⟨39, true, (275461/500000)⟩⟩, ⟨.polynomial 44, [39, 7, 47], ⟨49, true, (484663/1000000)⟩⟩, ⟨.polynomial 45, [106, 9, 87], ⟨15, true, (78191/250000)⟩⟩, ⟨.polynomial 46, [11, 105, 85], ⟨18, true, (103727/250000)⟩⟩, ⟨.polynomial 47, [6, 10, 84], ⟨69, true, (92009/250000)⟩⟩, ⟨.polynomial 48, [104, 102, 18], ⟨245, true, (86289/250000)⟩⟩, ⟨.polynomial 78, [105, 47, 18], ⟨247, true, (21193/50000)⟩⟩, ⟨.polynomial 49, [79, 106, 16], ⟨269, false, (14169/25000)⟩⟩]
def state43 : List Endpoint := [⟨269, false, (14169/25000)⟩, ⟨247, true, (21193/50000)⟩, ⟨245, true, (86289/250000)⟩, ⟨69, true, (92009/250000)⟩, ⟨18, true, (103727/250000)⟩, ⟨15, true, (78191/250000)⟩, ⟨49, true, (484663/1000000)⟩, ⟨39, true, (275461/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [48, 100, 20], ⟨347, true, (34553/100000)⟩⟩, ⟨.polynomial 67, [49, 100, 18], ⟨349, true, (209211/500000)⟩⟩, ⟨.polynomial 51, [102, 24, 11], ⟨378, true, (327797/1000000)⟩⟩, ⟨.polynomial 52, [25, 102, 44], ⟨389, true, (196529/500000)⟩⟩, ⟨.polynomial 53, [12, 99, 97], ⟨145, true, (342129/1000000)⟩⟩, ⟨.polynomial 54, [31, 94, 93], ⟨169, true, (18413/62500)⟩⟩, ⟨.polynomial 55, [48, 95, 24], ⟨189, true, (359901/1000000)⟩⟩, ⟨.polynomial 3, [47, 54, 123, 113, 88], ⟨29, true, (8151/62500)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (8151/62500)⟩, ⟨189, true, (359901/1000000)⟩, ⟨169, true, (18413/62500)⟩, ⟨145, true, (342129/1000000)⟩, ⟨389, true, (196529/500000)⟩, ⟨378, true, (327797/1000000)⟩, ⟨349, true, (209211/500000)⟩, ⟨347, true, (34553/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 68, [65, 105, 121, 3, 94], ⟨148, true, (35371/200000)⟩⟩, ⟨.polynomial 56, [37, 4, 14, 111, 84], ⟨14, true, (143369/500000)⟩⟩, ⟨.polynomial 58, [123, 65, 119, 107, 93], ⟨489, true, (346/3125)⟩⟩, ⟨.polynomial 69, [3, 29, 120, 115, 88], ⟨79, true, (94891/1000000)⟩⟩, ⟨.polynomial 79, [45, 1, 115, 108, 92], ⟨589, true, (115107/1000000)⟩⟩, ⟨.polynomial 59, [119, 101, 117, 30, 13], ⟨479, true, (5969/40000)⟩⟩, ⟨.polynomial 83, [118, 55, 117, 102, 14], ⟨789, true, (142171/1000000)⟩⟩, ⟨.polynomial 70, [123, 18, 11, 66, 51, 125, 92], ⟨36, true, (8139/50000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (8139/50000)⟩, ⟨789, true, (142171/1000000)⟩, ⟨479, true, (5969/40000)⟩, ⟨589, true, (115107/1000000)⟩, ⟨79, true, (94891/1000000)⟩, ⟨489, true, (346/3125)⟩, ⟨14, true, (143369/500000)⟩, ⟨148, true, (35371/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨36, true, (8139/50000)⟩, ⟨789, true, (142171/1000000)⟩, ⟨479, true, (5969/40000)⟩, ⟨589, true, (115107/1000000)⟩, ⟨79, true, (94891/1000000)⟩, ⟨489, true, (346/3125)⟩, ⟨14, true, (143369/500000)⟩, ⟨148, true, (35371/200000)⟩, ⟨29, true, (8151/62500)⟩, ⟨189, true, (359901/1000000)⟩, ⟨169, true, (18413/62500)⟩, ⟨145, true, (342129/1000000)⟩, ⟨389, true, (196529/500000)⟩, ⟨378, true, (327797/1000000)⟩, ⟨349, true, (209211/500000)⟩, ⟨347, true, (34553/100000)⟩, ⟨269, false, (14169/25000)⟩, ⟨247, true, (21193/50000)⟩, ⟨245, true, (86289/250000)⟩, ⟨18, true, (103727/250000)⟩, ⟨15, true, (78191/250000)⟩, ⟨49, true, (484663/1000000)⟩, ⟨39, true, (275461/500000)⟩, ⟨457, true, (156129/1000000)⟩, ⟨678, true, (53579/500000)⟩, ⟨67, true, (90189/500000)⟩, ⟨37, true, (5676/15625)⟩, ⟨347, false, (516049/1000000)⟩, ⟨247, false, (62769/100000)⟩, ⟨17, true, (31691/250000)⟩, ⟨16, true, (57227/250000)⟩, ⟨469, true, (215409/1000000)⟩, ⟨47, false, (487757/1000000)⟩, ⟨467, true, (142517/1000000)⟩, ⟨368, true, (127639/1000000)⟩, ⟨236, true, (517/4000)⟩, ⟨478, true, (132391/1000000)⟩, ⟨134, false, (131631/200000)⟩, ⟨13, true, (78017/250000)⟩, ⟨149, true, (334737/1000000)⟩, ⟨139, true, (349567/1000000)⟩, ⟨269, true, (374343/1000000)⟩, ⟨124, true, (104831/200000)⟩, ⟨239, true, (108273/250000)⟩, ⟨34, true, (14533/40000)⟩, ⟨24, true, (35889/100000)⟩, ⟨146, true, (34753/200000)⟩, ⟨267, true, (188343/1000000)⟩, ⟨237, true, (61773/250000)⟩, ⟨26, true, (17289/100000)⟩, ⟨268, true, (125117/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 38, 40, 41, 43, 44, 45, 46, 47, 51, 52, 55, 56, 61, 65, 66, 67, 68, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [19, 41, 9, 49, 90, 50, 61], ⟨126, true, (65667/250000)⟩⟩, ⟨.polynomial 80, [37, 36, 14, 87, 81, 48, 28], ⟨268, true, (5047/40000)⟩⟩, ⟨.polynomial 71, [47, 81, 88, 28, 95, 50, 29], ⟨26, true, (174673/1000000)⟩⟩, ⟨.polynomial 21, [80, 45, 86, 84, 46, 77, 55], ⟨237, true, (124689/500000)⟩⟩, ⟨.polynomial 22, [71, 46, 87, 50, 45, 78, 56], ⟨267, true, (95581/500000)⟩⟩, ⟨.polynomial 62, [92, 36, 17, 91, 48, 78, 61], ⟨346, true, (110681/1000000)⟩⟩, ⟨.polynomial 81, [101, 8, 96, 23, 14, 80, 38], ⟨129, true, (26827/200000)⟩⟩, ⟨.polynomial 23, [101, 81, 27, 22, 45, 30, 61], ⟨47, true, (242669/1000000)⟩⟩]
def state46 : List Endpoint := [⟨47, true, (242669/1000000)⟩, ⟨129, true, (26827/200000)⟩, ⟨346, true, (110681/1000000)⟩, ⟨267, true, (95581/500000)⟩, ⟨237, true, (124689/500000)⟩, ⟨26, true, (174673/1000000)⟩, ⟨268, true, (5047/40000)⟩, ⟨126, true, (65667/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [53, 78, 93, 99, 16, 31, 72], ⟨257, true, (141593/1000000)⟩⟩, ⟨.polynomial 25, [101, 19, 14, 39, 30, 78, 70], ⟨146, true, (43729/250000)⟩⟩, ⟨.polynomial 73, [55, 78, 95, 39, 18, 84, 74], ⟨127, true, (39947/250000)⟩⟩, ⟨.polynomial 82, [55, 79, 25, 40, 33, 85, 75], ⟨137, true, (82639/500000)⟩⟩, ⟨.polynomial 26, [104, 80, 17, 41, 100, 86, 76], ⟨178, true, (1001/8000)⟩⟩, ⟨.polynomial 74, [52, 47, 53, 86, 27, 82, 50], ⟨689, true, (173437/1000000)⟩⟩, ⟨.polynomial 30, [11, 107, 100], ⟨24, true, (360673/1000000)⟩⟩, ⟨.polynomial 63, [15, 108, 9], ⟨34, true, (366461/1000000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (366461/1000000)⟩, ⟨24, true, (360673/1000000)⟩, ⟨689, true, (173437/1000000)⟩, ⟨178, true, (1001/8000)⟩, ⟨137, true, (82639/500000)⟩, ⟨127, true, (39947/250000)⟩, ⟨146, true, (43729/250000)⟩, ⟨257, true, (141593/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 75, [42, 20, 93], ⟨39, true, (110231/200000)⟩⟩, ⟨.polynomial 33, [42, 21, 84], ⟨69, true, (368269/1000000)⟩⟩, ⟨.polynomial 34, [14, 101, 95], ⟨239, true, (217689/500000)⟩⟩, ⟨.polynomial 76, [105, 18, 9], ⟨124, true, (66323/125000)⟩⟩, ⟨.polynomial 35, [106, 15, 53], ⟨247, true, (426679/1000000)⟩⟩, ⟨.polynomial 77, [12, 104, 91], ⟨259, true, (327593/1000000)⟩⟩, ⟨.polynomial 64, [17, 20, 46], ⟨278, true, (84899/200000)⟩⟩, ⟨.polynomial 36, [18, 106, 90], ⟨269, true, (188581/500000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (188581/500000)⟩, ⟨278, true, (84899/200000)⟩, ⟨259, true, (327593/1000000)⟩, ⟨247, true, (426679/1000000)⟩, ⟨124, true, (66323/125000)⟩, ⟨239, true, (217689/500000)⟩, ⟨69, true, (368269/1000000)⟩, ⟨39, true, (110231/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨269, true, (188581/500000)⟩, ⟨278, true, (84899/200000)⟩, ⟨259, true, (327593/1000000)⟩, ⟨247, true, (426679/1000000)⟩, ⟨124, true, (66323/125000)⟩, ⟨239, true, (217689/500000)⟩, ⟨69, true, (368269/1000000)⟩, ⟨39, true, (110231/200000)⟩, ⟨34, true, (366461/1000000)⟩, ⟨24, true, (360673/1000000)⟩, ⟨689, true, (173437/1000000)⟩, ⟨178, true, (1001/8000)⟩, ⟨137, true, (82639/500000)⟩, ⟨127, true, (39947/250000)⟩, ⟨146, true, (43729/250000)⟩, ⟨47, true, (242669/1000000)⟩, ⟨129, true, (26827/200000)⟩, ⟨346, true, (110681/1000000)⟩, ⟨267, true, (95581/500000)⟩, ⟨237, true, (124689/500000)⟩, ⟨26, true, (174673/1000000)⟩, ⟨268, true, (5047/40000)⟩, ⟨126, true, (65667/250000)⟩, ⟨789, true, (142171/1000000)⟩, ⟨479, true, (5969/40000)⟩, ⟨589, true, (115107/1000000)⟩, ⟨489, true, (346/3125)⟩, ⟨14, true, (143369/500000)⟩, ⟨148, true, (35371/200000)⟩, ⟨29, true, (8151/62500)⟩, ⟨145, true, (342129/1000000)⟩, ⟨378, true, (327797/1000000)⟩, ⟨269, false, (14169/25000)⟩, ⟨245, true, (86289/250000)⟩, ⟨18, true, (103727/250000)⟩, ⟨15, true, (78191/250000)⟩, ⟨457, true, (156129/1000000)⟩, ⟨678, true, (53579/500000)⟩, ⟨247, false, (62769/100000)⟩, ⟨17, true, (31691/250000)⟩, ⟨469, true, (215409/1000000)⟩, ⟨467, true, (142517/1000000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 35, 37, 40, 42, 43, 44, 47, 48, 52, 53, 55, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 84, [74, 47, 23], ⟨278, false, (319999/500000)⟩⟩, ⟨.polynomial 37, [13, 69, 60], ⟨139, true, (175639/500000)⟩⟩, ⟨.polynomial 39, [67, 26, 61], ⟨149, true, (13409/40000)⟩⟩, ⟨.polynomial 41, [38], ⟨13, true, (78191/250000)⟩⟩, ⟨.polynomial 66, [34], ⟨134, false, (657871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [62, 82, 89, 25, 44, 18, 70], ⟨167, true, (27223/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [60, 69, 45, 88, 89, 73, 34], ⟨478, true, (4139/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 17, 13, 87, 94, 85, 12], ⟨236, true, (64747/500000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (64747/500000)⟩, ⟨478, true, (4139/31250)⟩, ⟨167, true, (27223/250000)⟩, ⟨134, false, (657871/1000000)⟩, ⟨13, true, (78191/250000)⟩, ⟨149, true, (13409/40000)⟩, ⟨139, true, (175639/500000)⟩, ⟨278, false, (319999/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 22, 30, 85, 56, 51], ⟨169, false, (11601/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [47, 50, 27, 86, 87, 80, 40], ⟨368, true, (31947/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [60, 50, 10, 87, 60], ⟨469, false, (405007/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 71, 32, 33, 44, 41, 78], ⟨456, true, (79793/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [61, 72, 33, 34, 15, 77, 5], ⟨467, true, (7161/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [45, 71, 87, 31, 22, 97, 68], ⟨47, false, (486763/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [46, 72, 88, 32, 87, 24], ⟨789, true, (71169/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [14, 52, 36, 33, 91, 39, 41], ⟨469, true, (53993/250000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (53993/250000)⟩, ⟨789, true, (71169/500000)⟩, ⟨47, false, (486763/1000000)⟩, ⟨467, true, (7161/50000)⟩, ⟨456, true, (79793/500000)⟩, ⟨469, false, (405007/1000000)⟩, ⟨368, true, (31947/250000)⟩, ⟨169, false, (11601/25000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [63, 26, 16, 37, 102, 50, 97], ⟨16, true, (231729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [64, 2, 91, 18, 103, 51, 98], ⟨17, true, (127207/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [65, 3, 92, 19, 47, 97], ⟨79, true, (47479/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [66, 4, 93, 20, 61, 69], ⟨247, false, (627237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [64, 83, 85, 56, 66, 15], ⟨347, false, (515859/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [64, 80, 45, 86, 29, 17, 28], ⟨37, true, (364837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [65, 81, 46, 87, 106, 5, 28], ⟨67, true, (181759/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 82, 47, 88, 87, 83, 33], ⟨678, true, (5367/50000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (5367/50000)⟩, ⟨67, true, (181759/1000000)⟩, ⟨37, true, (364837/1000000)⟩, ⟨347, false, (515859/1000000)⟩, ⟨247, false, (627237/1000000)⟩, ⟨79, true, (47479/500000)⟩, ⟨17, true, (127207/1000000)⟩, ⟨16, true, (231729/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 82, 83, 18, 54, 12, 90], ⟨457, true, (156273/1000000)⟩⟩, ⟨.polynomial 0, [3, 6, 93], ⟨39, true, (110559/200000)⟩⟩, ⟨.polynomial 44, [41, 7, 50], ⟨49, true, (121713/250000)⟩⟩, ⟨.polynomial 45, [109, 9, 90], ⟨15, true, (313207/1000000)⟩⟩, ⟨.polynomial 46, [11, 108, 88], ⟨18, true, (417729/1000000)⟩⟩, ⟨.polynomial 47, [6, 10, 87], ⟨69, true, (369717/1000000)⟩⟩, ⟨.polynomial 48, [107, 105, 18], ⟨245, true, (172793/500000)⟩⟩, ⟨.polynomial 78, [108, 49, 18], ⟨247, true, (213691/500000)⟩⟩]
def state52 : List Endpoint := [⟨247, true, (213691/500000)⟩, ⟨245, true, (172793/500000)⟩, ⟨69, true, (369717/1000000)⟩, ⟨18, true, (417729/1000000)⟩, ⟨15, true, (313207/1000000)⟩, ⟨49, true, (121713/250000)⟩, ⟨39, true, (110559/200000)⟩, ⟨457, true, (156273/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [82, 109, 16], ⟨269, false, (566197/1000000)⟩⟩, ⟨.polynomial 50, [50, 103, 20], ⟨347, true, (346901/1000000)⟩⟩, ⟨.polynomial 67, [51, 103, 18], ⟨349, true, (419653/1000000)⟩⟩, ⟨.polynomial 51, [105, 25, 11], ⟨378, true, (5127/15625)⟩⟩, ⟨.polynomial 52, [26, 105, 46], ⟨389, true, (15769/40000)⟩⟩, ⟨.polynomial 53, [12, 102, 100], ⟨145, true, (342273/1000000)⟩⟩, ⟨.polynomial 54, [32, 97, 96], ⟨169, true, (73723/250000)⟩⟩, ⟨.polynomial 55, [50, 98, 24], ⟨189, true, (360463/1000000)⟩⟩]
def state53 : List Endpoint := [⟨189, true, (360463/1000000)⟩, ⟨169, true, (73723/250000)⟩, ⟨145, true, (342273/1000000)⟩, ⟨389, true, (15769/40000)⟩, ⟨378, true, (5127/15625)⟩, ⟨349, true, (419653/1000000)⟩, ⟨347, true, (346901/1000000)⟩, ⟨269, false, (566197/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨189, true, (360463/1000000)⟩, ⟨169, true, (73723/250000)⟩, ⟨145, true, (342273/1000000)⟩, ⟨389, true, (15769/40000)⟩, ⟨378, true, (5127/15625)⟩, ⟨349, true, (419653/1000000)⟩, ⟨347, true, (346901/1000000)⟩, ⟨269, false, (566197/1000000)⟩, ⟨247, true, (213691/500000)⟩, ⟨245, true, (172793/500000)⟩, ⟨69, true, (369717/1000000)⟩, ⟨18, true, (417729/1000000)⟩, ⟨15, true, (313207/1000000)⟩, ⟨49, true, (121713/250000)⟩, ⟨39, true, (110559/200000)⟩, ⟨457, true, (156273/1000000)⟩, ⟨678, true, (5367/50000)⟩, ⟨67, true, (181759/1000000)⟩, ⟨37, true, (364837/1000000)⟩, ⟨347, false, (515859/1000000)⟩, ⟨247, false, (627237/1000000)⟩, ⟨17, true, (127207/1000000)⟩, ⟨16, true, (231729/1000000)⟩, ⟨469, true, (53993/250000)⟩, ⟨789, true, (71169/500000)⟩, ⟨47, false, (486763/1000000)⟩, ⟨467, true, (7161/50000)⟩, ⟨469, false, (405007/1000000)⟩, ⟨368, true, (31947/250000)⟩, ⟨236, true, (64747/500000)⟩, ⟨478, true, (4139/31250)⟩, ⟨134, false, (657871/1000000)⟩, ⟨13, true, (78191/250000)⟩, ⟨149, true, (13409/40000)⟩, ⟨139, true, (175639/500000)⟩, ⟨269, true, (188581/500000)⟩, ⟨259, true, (327593/1000000)⟩, ⟨124, true, (66323/125000)⟩, ⟨239, true, (217689/500000)⟩, ⟨34, true, (366461/1000000)⟩, ⟨24, true, (360673/1000000)⟩, ⟨689, true, (173437/1000000)⟩, ⟨146, true, (43729/250000)⟩, ⟨129, true, (26827/200000)⟩, ⟨267, true, (95581/500000)⟩, ⟨237, true, (124689/500000)⟩, ⟨26, true, (174673/1000000)⟩, ⟨589, true, (115107/1000000)⟩, ⟨14, true, (143369/500000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 37, 38, 40, 42, 44, 45, 48, 49, 50, 54, 56, 58, 59, 60, 65, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 3, [40, 43, 93, 83, 58], ⟨29, true, (6573/50000)⟩⟩, ⟨.polynomial 68, [49, 75, 91, 3, 64], ⟨148, true, (44261/250000)⟩⟩, ⟨.polynomial 56, [34, 4, 14, 81, 54], ⟨14, true, (143649/500000)⟩⟩, ⟨.polynomial 85, [87, 44, 38, 74, 30], ⟨268, true, (126431/1000000)⟩⟩, ⟨.polynomial 58, [94, 51, 90, 78, 64], ⟨489, true, (55391/500000)⟩⟩, ⟨.polynomial 69, [4, 29, 91, 86, 59], ⟨79, true, (11891/125000)⟩⟩, ⟨.polynomial 79, [42, 1, 86, 79, 63], ⟨589, true, (23043/200000)⟩⟩, ⟨.polynomial 59, [90, 72, 88, 30, 14], ⟨479, true, (74733/500000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (74733/500000)⟩, ⟨589, true, (23043/200000)⟩, ⟨79, true, (11891/125000)⟩, ⟨489, true, (55391/500000)⟩, ⟨268, true, (126431/1000000)⟩, ⟨14, true, (143649/500000)⟩, ⟨148, true, (44261/250000)⟩, ⟨29, true, (6573/50000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [89, 49, 88, 73, 15], ⟨789, true, (142479/1000000)⟩⟩, ⟨.polynomial 70, [94, 19, 12, 55, 47, 96, 63], ⟨36, true, (41059/250000)⟩⟩, ⟨.polynomial 60, [21, 45, 10, 56, 98, 6, 69], ⟨126, true, (33277/125000)⟩⟩, ⟨.polynomial 80, [41, 40, 15, 95, 89, 55, 30], ⟨268, true, (63433/500000)⟩⟩, ⟨.polynomial 71, [52, 89, 96, 30, 103, 57, 31], ⟨26, true, (87877/500000)⟩⟩, ⟨.polynomial 21, [88, 50, 94, 92, 51, 85, 63], ⟨237, true, (62733/250000)⟩⟩, ⟨.polynomial 22, [79, 51, 95, 56, 49, 86, 64], ⟨267, true, (24127/125000)⟩⟩, ⟨.polynomial 62, [100, 38, 18, 99, 53, 86, 69], ⟨346, true, (27777/250000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (27777/250000)⟩, ⟨267, true, (24127/125000)⟩, ⟨237, true, (62733/250000)⟩, ⟨26, true, (87877/500000)⟩, ⟨268, true, (63433/500000)⟩, ⟨126, true, (33277/125000)⟩, ⟨36, true, (41059/250000)⟩, ⟨789, true, (142479/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [109, 8, 104, 24, 15, 88, 41], ⟨129, true, (135327/1000000)⟩⟩, ⟨.polynomial 23, [109, 89, 29, 23, 49, 32, 69], ⟨47, true, (243531/1000000)⟩⟩, ⟨.polynomial 72, [58, 86, 101, 107, 17, 33, 80], ⟨257, true, (142009/1000000)⟩⟩, ⟨.polynomial 25, [109, 20, 14, 41, 32, 86, 78], ⟨146, true, (35123/200000)⟩⟩, ⟨.polynomial 73, [60, 86, 103, 41, 19, 92, 82], ⟨127, true, (16047/100000)⟩⟩, ⟨.polynomial 82, [60, 87, 26, 42, 35, 93, 83], ⟨137, true, (33249/200000)⟩⟩, ⟨.polynomial 26, [112, 88, 17, 43, 108, 94, 84], ⟨178, true, (125193/1000000)⟩⟩, ⟨.polynomial 74, [56, 51, 57, 94, 28, 90, 54], ⟨689, true, (87049/500000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (87049/500000)⟩, ⟨178, true, (125193/1000000)⟩, ⟨137, true, (33249/200000)⟩, ⟨127, true, (16047/100000)⟩, ⟨146, true, (35123/200000)⟩, ⟨257, true, (142009/1000000)⟩, ⟨47, true, (243531/1000000)⟩, ⟨129, true, (135327/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨689, true, (87049/500000)⟩, ⟨178, true, (125193/1000000)⟩, ⟨137, true, (33249/200000)⟩, ⟨127, true, (16047/100000)⟩, ⟨146, true, (35123/200000)⟩, ⟨257, true, (142009/1000000)⟩, ⟨47, true, (243531/1000000)⟩, ⟨129, true, (135327/1000000)⟩, ⟨346, true, (27777/250000)⟩, ⟨267, true, (24127/125000)⟩, ⟨237, true, (62733/250000)⟩, ⟨26, true, (87877/500000)⟩, ⟨268, true, (63433/500000)⟩, ⟨126, true, (33277/125000)⟩, ⟨36, true, (41059/250000)⟩, ⟨789, true, (142479/1000000)⟩, ⟨479, true, (74733/500000)⟩, ⟨589, true, (23043/200000)⟩, ⟨79, true, (11891/125000)⟩, ⟨489, true, (55391/500000)⟩, ⟨14, true, (143649/500000)⟩, ⟨148, true, (44261/250000)⟩, ⟨29, true, (6573/50000)⟩, ⟨145, true, (342273/1000000)⟩, ⟨378, true, (5127/15625)⟩, ⟨269, false, (566197/1000000)⟩, ⟨245, true, (172793/500000)⟩, ⟨18, true, (417729/1000000)⟩, ⟨15, true, (313207/1000000)⟩, ⟨457, true, (156273/1000000)⟩, ⟨678, true, (5367/50000)⟩, ⟨67, true, (181759/1000000)⟩, ⟨37, true, (364837/1000000)⟩, ⟨247, false, (627237/1000000)⟩, ⟨17, true, (127207/1000000)⟩, ⟨469, true, (53993/250000)⟩, ⟨467, true, (7161/50000)⟩, ⟨248, true, (118523/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 28, 31, 33, 35, 36, 39, 40, 41, 42, 44, 45, 47, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [11, 79, 72], ⟨24, true, (180877/500000)⟩⟩, ⟨.polynomial 63, [15, 80, 9], ⟨34, true, (46043/125000)⟩⟩, ⟨.polynomial 75, [34, 20, 65], ⟨39, true, (110593/200000)⟩⟩, ⟨.polynomial 33, [34, 21, 56], ⟨69, true, (369887/1000000)⟩⟩, ⟨.polynomial 34, [14, 73, 67], ⟨239, true, (109233/250000)⟩⟩, ⟨.polynomial 76, [77, 18, 9], ⟨124, true, (534831/1000000)⟩⟩, ⟨.polynomial 35, [78, 15, 42], ⟨247, true, (107309/250000)⟩⟩, ⟨.polynomial 77, [12, 76, 63], ⟨259, true, (328009/1000000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (328009/1000000)⟩, ⟨247, true, (107309/250000)⟩, ⟨124, true, (534831/1000000)⟩, ⟨239, true, (109233/250000)⟩, ⟨69, true, (369887/1000000)⟩, ⟨39, true, (110593/200000)⟩, ⟨34, true, (46043/125000)⟩, ⟨24, true, (180877/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 64, [17, 20, 38], ⟨278, true, (213611/500000)⟩⟩, ⟨.polynomial 36, [18, 78, 62], ⟨269, true, (47377/125000)⟩⟩, ⟨.polynomial 84, [79, 52, 25], ⟨278, false, (63969/100000)⟩⟩, ⟨.polynomial 37, [13, 74, 65], ⟨139, true, (70449/200000)⟩⟩, ⟨.polynomial 39, [72, 28, 66], ⟨149, true, (167733/500000)⟩⟩, ⟨.polynomial 41, [41], ⟨13, true, (313207/1000000)⟩⟩, ⟨.polynomial 66, [37], ⟨134, false, (657727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 87, 94, 26, 49, 18, 75], ⟨167, true, (10907/100000)⟩⟩]
def state58 : List Endpoint := [⟨167, true, (10907/100000)⟩, ⟨134, false, (657727/1000000)⟩, ⟨13, true, (313207/1000000)⟩, ⟨149, true, (167733/500000)⟩, ⟨139, true, (70449/200000)⟩, ⟨278, false, (63969/100000)⟩, ⟨269, true, (47377/125000)⟩, ⟨278, true, (213611/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 74, 50, 93, 94, 78, 37], ⟨478, true, (33119/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [63, 21, 30, 89, 60, 55], ⟨169, false, (116009/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 54, 27, 90, 91, 84, 42], ⟨368, true, (63931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [64, 54, 9, 91, 64], ⟨469, false, (403153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [64, 75, 32, 33, 46, 43, 82], ⟨456, true, (79933/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 76, 33, 34, 14, 81, 4], ⟨467, true, (143687/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [47, 75, 91, 31, 21, 101, 72], ⟨47, false, (486239/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [48, 76, 92, 32, 91, 23], ⟨789, true, (35647/250000)⟩⟩]
def state59 : List Endpoint := [⟨789, true, (35647/250000)⟩, ⟨47, false, (486239/1000000)⟩, ⟨467, true, (143687/1000000)⟩, ⟨456, true, (79933/500000)⟩, ⟨469, false, (403153/1000000)⟩, ⟨368, true, (63931/500000)⟩, ⟨169, false, (116009/250000)⟩, ⟨478, true, (33119/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [13, 54, 36, 33, 95, 40, 43], ⟨469, true, (216317/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [67, 25, 15, 37, 106, 52, 101], ⟨16, true, (7301/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [68, 2, 95, 17, 107, 53, 102], ⟨17, true, (127507/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [69, 3, 96, 18, 49, 101], ⟨79, true, (47583/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [70, 4, 97, 19, 65, 73], ⟨247, false, (626987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 87, 89, 58, 70, 14], ⟨347, false, (515763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [68, 84, 46, 90, 28, 16, 27], ⟨37, true, (18289/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 85, 47, 91, 110, 5, 27], ⟨67, true, (182657/1000000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (182657/1000000)⟩, ⟨37, true, (18289/50000)⟩, ⟨347, false, (515763/1000000)⟩, ⟨247, false, (626987/1000000)⟩, ⟨79, true, (47583/500000)⟩, ⟨17, true, (127507/1000000)⟩, ⟨16, true, (7301/31250)⟩, ⟨469, true, (216317/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 86, 48, 92, 91, 87, 32], ⟨678, true, (53729/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 86, 87, 17, 56, 12, 94], ⟨457, true, (156359/1000000)⟩⟩, ⟨.polynomial 0, [3, 6, 97], ⟨39, true, (276973/500000)⟩⟩, ⟨.polynomial 44, [41, 7, 51], ⟨49, true, (488163/1000000)⟩⟩, ⟨.polynomial 45, [113, 9, 94], ⟨15, true, (313507/1000000)⟩⟩, ⟨.polynomial 46, [11, 112, 92], ⟨18, true, (26227/62500)⟩⟩, ⟨.polynomial 47, [6, 10, 91], ⟨69, true, (370823/1000000)⟩⟩, ⟨.polynomial 48, [111, 109, 18], ⟨245, true, (172933/500000)⟩⟩]
def state61 : List Endpoint := [⟨245, true, (172933/500000)⟩, ⟨69, true, (370823/1000000)⟩, ⟨18, true, (26227/62500)⟩, ⟨15, true, (313507/1000000)⟩, ⟨49, true, (488163/1000000)⟩, ⟨39, true, (276973/500000)⟩, ⟨457, true, (156359/1000000)⟩, ⟨678, true, (53729/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨245, true, (172933/500000)⟩, ⟨69, true, (370823/1000000)⟩, ⟨18, true, (26227/62500)⟩, ⟨15, true, (313507/1000000)⟩, ⟨49, true, (488163/1000000)⟩, ⟨39, true, (276973/500000)⟩, ⟨457, true, (156359/1000000)⟩, ⟨678, true, (53729/500000)⟩, ⟨67, true, (182657/1000000)⟩, ⟨37, true, (18289/50000)⟩, ⟨347, false, (515763/1000000)⟩, ⟨247, false, (626987/1000000)⟩, ⟨17, true, (127507/1000000)⟩, ⟨16, true, (7301/31250)⟩, ⟨469, true, (216317/1000000)⟩, ⟨789, true, (35647/250000)⟩, ⟨47, false, (486239/1000000)⟩, ⟨467, true, (143687/1000000)⟩, ⟨469, false, (403153/1000000)⟩, ⟨368, true, (63931/500000)⟩, ⟨167, true, (10907/100000)⟩, ⟨134, false, (657727/1000000)⟩, ⟨13, true, (313207/1000000)⟩, ⟨149, true, (167733/500000)⟩, ⟨139, true, (70449/200000)⟩, ⟨269, true, (47377/125000)⟩, ⟨259, true, (328009/1000000)⟩, ⟨124, true, (534831/1000000)⟩, ⟨239, true, (109233/250000)⟩, ⟨34, true, (46043/125000)⟩, ⟨24, true, (180877/500000)⟩, ⟨689, true, (87049/500000)⟩, ⟨178, true, (125193/1000000)⟩, ⟨146, true, (35123/200000)⟩, ⟨129, true, (135327/1000000)⟩, ⟨346, true, (27777/250000)⟩, ⟨267, true, (24127/125000)⟩, ⟨237, true, (62733/250000)⟩, ⟨26, true, (87877/500000)⟩, ⟨589, true, (23043/200000)⟩, ⟨14, true, (143649/500000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨135, false, (106749/125000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (54242726613/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 30, 32, 34, 35, 38, 39, 40, 41, 44, 47, 48, 49, 50, 51, 57, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 78, [75, 36, 17], ⟨247, true, (429703/1000000)⟩⟩, ⟨.polynomial 49, [49, 76, 15], ⟨269, false, (141463/250000)⟩⟩, ⟨.polynomial 50, [37, 70, 19], ⟨347, true, (69559/200000)⟩⟩, ⟨.polynomial 67, [38, 70, 17], ⟨349, true, (16817/40000)⟩⟩, ⟨.polynomial 51, [72, 23, 11], ⟨378, true, (1026/3125)⟩⟩, ⟨.polynomial 52, [24, 72, 36], ⟨389, true, (4937/12500)⟩⟩, ⟨.polynomial 53, [12, 69, 67], ⟨145, true, (342359/1000000)⟩⟩, ⟨.polynomial 54, [27, 64, 63], ⟨169, true, (29507/100000)⟩⟩]
def state62 : List Endpoint := [⟨169, true, (29507/100000)⟩, ⟨145, true, (342359/1000000)⟩, ⟨389, true, (4937/12500)⟩, ⟨378, true, (1026/3125)⟩, ⟨349, true, (16817/40000)⟩, ⟨347, true, (69559/200000)⟩, ⟨269, false, (141463/250000)⟩, ⟨247, true, (429703/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 55, [40, 65, 23], ⟨189, true, (360781/1000000)⟩⟩, ⟨.polynomial 3, [39, 43, 93, 83, 58], ⟨29, true, (13213/100000)⟩⟩, ⟨.polynomial 68, [50, 75, 91, 3, 64], ⟨148, true, (88577/500000)⟩⟩, ⟨.polynomial 85, [86, 42, 36, 73, 29], ⟨268, true, (127593/1000000)⟩⟩, ⟨.polynomial 58, [93, 51, 89, 77, 63], ⟨489, true, (3463/31250)⟩⟩, ⟨.polynomial 69, [3, 28, 90, 85, 58], ⟨79, true, (3811/40000)⟩⟩, ⟨.polynomial 79, [40, 1, 85, 78, 62], ⟨589, true, (115281/1000000)⟩⟩, ⟨.polynomial 59, [89, 71, 87, 29, 13], ⟨479, true, (74807/500000)⟩⟩]
def state63 : List Endpoint := [⟨479, true, (74807/500000)⟩, ⟨589, true, (115281/1000000)⟩, ⟨79, true, (3811/40000)⟩, ⟨489, true, (3463/31250)⟩, ⟨268, true, (127593/1000000)⟩, ⟨148, true, (88577/500000)⟩, ⟨29, true, (13213/100000)⟩, ⟨189, true, (360781/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 83, [88, 47, 87, 72, 14], ⟨789, true, (5707/40000)⟩⟩, ⟨.polynomial 70, [93, 18, 11, 55, 45, 95, 62], ⟨36, true, (165153/1000000)⟩⟩, ⟨.polynomial 60, [20, 43, 9, 56, 97, 6, 68], ⟨126, true, (53713/200000)⟩⟩, ⟨.polynomial 71, [49, 87, 94, 28, 101, 56, 29], ⟨26, true, (11027/62500)⟩⟩, ⟨.polynomial 21, [86, 47, 92, 90, 48, 83, 61], ⟨237, true, (125983/500000)⟩⟩, ⟨.polynomial 22, [77, 48, 93, 54, 46, 84, 62], ⟨267, true, (48557/250000)⟩⟩, ⟨.polynomial 62, [98, 36, 16, 97, 50, 84, 67], ⟨346, true, (27847/250000)⟩⟩, ⟨.polynomial 81, [107, 7, 102, 22, 13, 86, 39], ⟨129, true, (68037/500000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (68037/500000)⟩, ⟨346, true, (27847/250000)⟩, ⟨267, true, (48557/250000)⟩, ⟨237, true, (125983/500000)⟩, ⟨26, true, (11027/62500)⟩, ⟨126, true, (53713/200000)⟩, ⟨36, true, (165153/1000000)⟩, ⟨789, true, (5707/40000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 23, [107, 87, 27, 21, 46, 30, 67], ⟨47, true, (122047/500000)⟩⟩, ⟨.polynomial 25, [106, 17, 12, 38, 29, 83, 75], ⟨146, true, (88031/500000)⟩⟩, ⟨.polynomial 73, [56, 83, 100, 38, 16, 89, 79], ⟨127, true, (32183/200000)⟩⟩, ⟨.polynomial 82, [56, 84, 23, 39, 32, 90, 80], ⟨137, true, (166851/1000000)⟩⟩, ⟨.polynomial 26, [109, 85, 15, 40, 105, 91, 81], ⟨178, true, (62619/500000)⟩⟩, ⟨.polynomial 74, [52, 48, 53, 91, 25, 87, 50], ⟨689, true, (174467/1000000)⟩⟩, ⟨.polynomial 30, [10, 112, 105], ⟨24, true, (5663/15625)⟩⟩, ⟨.polynomial 63, [13, 113, 8], ⟨34, true, (369541/1000000)⟩⟩]
def state65 : List Endpoint := [⟨34, true, (369541/1000000)⟩, ⟨24, true, (5663/15625)⟩, ⟨689, true, (174467/1000000)⟩, ⟨178, true, (62619/500000)⟩, ⟨137, true, (166851/1000000)⟩, ⟨127, true, (32183/200000)⟩, ⟨146, true, (88031/500000)⟩, ⟨47, true, (122047/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨34, true, (369541/1000000)⟩, ⟨24, true, (5663/15625)⟩, ⟨689, true, (174467/1000000)⟩, ⟨178, true, (62619/500000)⟩, ⟨137, true, (166851/1000000)⟩, ⟨127, true, (32183/200000)⟩, ⟨146, true, (88031/500000)⟩, ⟨47, true, (122047/500000)⟩, ⟨129, true, (68037/500000)⟩, ⟨346, true, (27847/250000)⟩, ⟨267, true, (48557/250000)⟩, ⟨237, true, (125983/500000)⟩, ⟨26, true, (11027/62500)⟩, ⟨126, true, (53713/200000)⟩, ⟨789, true, (5707/40000)⟩, ⟨479, true, (74807/500000)⟩, ⟨589, true, (115281/1000000)⟩, ⟨79, true, (3811/40000)⟩, ⟨489, true, (3463/31250)⟩, ⟨268, true, (127593/1000000)⟩, ⟨148, true, (88577/500000)⟩, ⟨29, true, (13213/100000)⟩, ⟨145, true, (342359/1000000)⟩, ⟨378, true, (1026/3125)⟩, ⟨269, false, (141463/250000)⟩, ⟨245, true, (172933/500000)⟩, ⟨18, true, (26227/62500)⟩, ⟨15, true, (313507/1000000)⟩, ⟨457, true, (156359/1000000)⟩, ⟨678, true, (53729/500000)⟩, ⟨67, true, (182657/1000000)⟩, ⟨37, true, (18289/50000)⟩, ⟨247, false, (626987/1000000)⟩, ⟨17, true, (127507/1000000)⟩, ⟨469, true, (216317/1000000)⟩, ⟨467, true, (143687/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨145, false, (69804841179/125000000000)⟩, ⟨345, false, (9259989487/20000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨15, false, (39761547273/62500000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 30, 32, 34, 35, 38, 39, 40, 41, 43, 44, 46, 49, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 75, [31, 17, 59], ⟨39, true, (110811/200000)⟩⟩, ⟨.polynomial 33, [31, 18, 50], ⟨69, true, (92733/250000)⟩⟩, ⟨.polynomial 34, [13, 67, 61], ⟨239, true, (218983/500000)⟩⟩, ⟨.polynomial 76, [71, 16, 9], ⟨124, true, (537627/1000000)⟩⟩, ⟨.polynomial 35, [72, 14, 39], ⟨247, true, (86183/200000)⟩⟩, ⟨.polynomial 64, [15, 24, 34], ⟨278, true, (429279/1000000)⟩⟩, ⟨.polynomial 36, [16, 71, 55], ⟨269, true, (95057/250000)⟩⟩, ⟨.polynomial 84, [72, 46, 21], ⟨278, false, (319747/500000)⟩⟩]
def state66 : List Endpoint := [⟨278, false, (319747/500000)⟩, ⟨269, true, (95057/250000)⟩, ⟨278, true, (429279/1000000)⟩, ⟨247, true, (86183/200000)⟩, ⟨124, true, (537627/1000000)⟩, ⟨239, true, (218983/500000)⟩, ⟨69, true, (92733/250000)⟩, ⟨39, true, (110811/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 37, [12, 67, 58], ⟨139, true, (352851/1000000)⟩⟩, ⟨.polynomial 39, [65, 24, 59], ⟨149, true, (167807/500000)⟩⟩, ⟨.polynomial 41, [37], ⟨13, true, (313507/1000000)⟩⟩, ⟨.polynomial 66, [33], ⟨134, false, (657641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [60, 80, 87, 24, 45, 17, 68], ⟨167, true, (27297/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 67, 46, 86, 87, 71, 33], ⟨478, true, (33123/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 20, 27, 82, 54, 50], ⟨169, false, (464033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [47, 50, 25, 83, 84, 77, 38], ⟨368, true, (3997/31250)⟩⟩]
def state67 : List Endpoint := [⟨368, true, (3997/31250)⟩, ⟨169, false, (464033/1000000)⟩, ⟨478, true, (33123/250000)⟩, ⟨167, true, (27297/250000)⟩, ⟨134, false, (657641/1000000)⟩, ⟨13, true, (313507/1000000)⟩, ⟨149, true, (167807/500000)⟩, ⟨139, true, (352851/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [58, 50, 9, 84, 58], ⟨469, false, (401941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [58, 68, 36, 30, 42, 39, 75], ⟨456, true, (160131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [59, 69, 37, 31, 13, 74, 4], ⟨467, true, (71997/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [43, 68, 84, 29, 20, 94, 66], ⟨47, false, (97183/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [44, 69, 85, 30, 84, 22], ⟨789, true, (28547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [13, 50, 40, 31, 88, 36, 39], ⟨469, true, (27069/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [61, 24, 15, 41, 98, 48, 94], ⟨16, true, (234909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [62, 2, 88, 17, 99, 49, 95], ⟨17, true, (127709/1000000)⟩⟩]
def state68 : List Endpoint := [⟨17, true, (127709/1000000)⟩, ⟨16, true, (234909/1000000)⟩, ⟨469, true, (27069/125000)⟩, ⟨789, true, (28547/200000)⟩, ⟨47, false, (97183/200000)⟩, ⟨467, true, (71997/500000)⟩, ⟨456, true, (160131/1000000)⟩, ⟨469, false, (401941/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [63, 3, 89, 18, 45, 94], ⟨79, true, (95297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [62, 79, 81, 53, 63, 13], ⟨347, false, (257853/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [62, 76, 41, 82, 26, 15, 25], ⟨37, true, (366381/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 77, 42, 83, 102, 4, 25], ⟨67, true, (733/4000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 77, 78, 15, 50, 10, 85], ⟨457, true, (156429/1000000)⟩⟩, ⟨.polynomial 44, [36, 4, 44], ⟨49, true, (97801/200000)⟩⟩, ⟨.polynomial 45, [103, 6, 84], ⟨15, true, (313709/1000000)⟩⟩, ⟨.polynomial 46, [8, 102, 82], ⟨18, true, (420909/1000000)⟩⟩]
def state69 : List Endpoint := [⟨18, true, (420909/1000000)⟩, ⟨15, true, (313709/1000000)⟩, ⟨49, true, (97801/200000)⟩, ⟨457, true, (156429/1000000)⟩, ⟨67, true, (733/4000)⟩, ⟨37, true, (366381/1000000)⟩, ⟨347, false, (257853/500000)⟩, ⟨79, true, (95297/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨18, true, (420909/1000000)⟩, ⟨15, true, (313709/1000000)⟩, ⟨49, true, (97801/200000)⟩, ⟨457, true, (156429/1000000)⟩, ⟨67, true, (733/4000)⟩, ⟨37, true, (366381/1000000)⟩, ⟨347, false, (257853/500000)⟩, ⟨79, true, (95297/1000000)⟩, ⟨17, true, (127709/1000000)⟩, ⟨16, true, (234909/1000000)⟩, ⟨469, true, (27069/125000)⟩, ⟨789, true, (28547/200000)⟩, ⟨47, false, (97183/200000)⟩, ⟨467, true, (71997/500000)⟩, ⟨456, true, (160131/1000000)⟩, ⟨469, false, (401941/1000000)⟩, ⟨368, true, (3997/31250)⟩, ⟨167, true, (27297/250000)⟩, ⟨134, false, (657641/1000000)⟩, ⟨149, true, (167807/500000)⟩, ⟨139, true, (352851/1000000)⟩, ⟨269, true, (95057/250000)⟩, ⟨124, true, (537627/1000000)⟩, ⟨239, true, (218983/500000)⟩, ⟨24, true, (5663/15625)⟩, ⟨689, true, (174467/1000000)⟩, ⟨178, true, (62619/500000)⟩, ⟨146, true, (88031/500000)⟩, ⟨129, true, (68037/500000)⟩, ⟨346, true, (27847/250000)⟩, ⟨267, true, (48557/250000)⟩, ⟨237, true, (125983/500000)⟩, ⟨26, true, (11027/62500)⟩, ⟨589, true, (115281/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨249, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨89, false, (872496625507/1000000000000)⟩, ⟨58, false, (436247700707/500000000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 25, 28, 29, 33, 34, 35, 38, 40, 41, 42, 43, 44, 48, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 47, [4, 7, 44], ⟨69, true, (371547/1000000)⟩⟩, ⟨.polynomial 48, [64, 62, 15], ⟨245, true, (346131/1000000)⟩⟩, ⟨.polynomial 78, [65, 32, 15], ⟨247, true, (215611/500000)⟩⟩, ⟨.polynomial 49, [41, 66, 13], ⟨269, false, (565617/1000000)⟩⟩, ⟨.polynomial 67, [33, 59, 14], ⟨349, true, (21047/50000)⟩⟩, ⟨.polynomial 52, [21, 60, 30], ⟨389, true, (395371/1000000)⟩⟩, ⟨.polynomial 53, [9, 57, 55], ⟨145, true, (342429/1000000)⟩⟩, ⟨.polynomial 54, [24, 52, 51], ⟨169, true, (73797/250000)⟩⟩]
def state70 : List Endpoint := [⟨169, true, (73797/250000)⟩, ⟨145, true, (342429/1000000)⟩, ⟨389, true, (395371/1000000)⟩, ⟨349, true, (21047/50000)⟩, ⟨269, false, (565617/1000000)⟩, ⟨247, true, (215611/500000)⟩, ⟨245, true, (346131/1000000)⟩, ⟨69, true, (371547/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 55, [34, 53, 19], ⟨189, true, (360973/1000000)⟩⟩, ⟨.polynomial 3, [33, 37, 80, 71, 48], ⟨29, true, (16569/125000)⟩⟩, ⟨.polynomial 85, [73, 35, 31, 60, 25], ⟨268, true, (128343/1000000)⟩⟩, ⟨.polynomial 58, [80, 44, 76, 64, 52], ⟨489, true, (110837/1000000)⟩⟩, ⟨.polynomial 69, [2, 23, 77, 72, 47], ⟨79, true, (47683/500000)⟩⟩, ⟨.polynomial 59, [75, 57, 73, 23, 9], ⟨479, true, (74857/500000)⟩⟩, ⟨.polynomial 70, [78, 13, 8, 46, 37, 80, 49], ⟨36, true, (5179/31250)⟩⟩, ⟨.polynomial 60, [15, 36, 6, 47, 82, 4, 55], ⟨126, true, (270103/1000000)⟩⟩]
def state71 : List Endpoint := [⟨126, true, (270103/1000000)⟩, ⟨36, true, (5179/31250)⟩, ⟨479, true, (74857/500000)⟩, ⟨79, true, (47683/500000)⟩, ⟨489, true, (110837/1000000)⟩, ⟨268, true, (128343/1000000)⟩, ⟨29, true, (16569/125000)⟩, ⟨189, true, (360973/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 71, [40, 72, 79, 21, 86, 47, 22], ⟨26, true, (176869/1000000)⟩⟩, ⟨.polynomial 21, [71, 39, 77, 75, 40, 68, 51], ⟨237, true, (252649/1000000)⟩⟩, ⟨.polynomial 22, [62, 40, 78, 45, 39, 69, 52], ⟨267, true, (97511/500000)⟩⟩, ⟨.polynomial 62, [83, 29, 13, 82, 42, 69, 54], ⟨346, true, (55783/500000)⟩⟩, ⟨.polynomial 81, [91, 6, 87, 17, 10, 71, 32], ⟨129, true, (27311/200000)⟩⟩, ⟨.polynomial 25, [90, 13, 9, 30, 23, 67, 61], ⟨146, true, (176357/1000000)⟩⟩, ⟨.polynomial 73, [46, 67, 84, 30, 12, 73, 64], ⟨127, true, (32241/200000)⟩⟩, ⟨.polynomial 74, [42, 39, 43, 73, 18, 69, 41], ⟨689, true, (87349/500000)⟩⟩]
def state72 : List Endpoint := [⟨689, true, (87349/500000)⟩, ⟨127, true, (32241/200000)⟩, ⟨146, true, (176357/1000000)⟩, ⟨129, true, (27311/200000)⟩, ⟨346, true, (55783/500000)⟩, ⟨267, true, (97511/500000)⟩, ⟨237, true, (252649/1000000)⟩, ⟨26, true, (176869/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨689, true, (87349/500000)⟩, ⟨127, true, (32241/200000)⟩, ⟨146, true, (176357/1000000)⟩, ⟨129, true, (27311/200000)⟩, ⟨346, true, (55783/500000)⟩, ⟨267, true, (97511/500000)⟩, ⟨237, true, (252649/1000000)⟩, ⟨26, true, (176869/1000000)⟩, ⟨126, true, (270103/1000000)⟩, ⟨36, true, (5179/31250)⟩, ⟨479, true, (74857/500000)⟩, ⟨79, true, (47683/500000)⟩, ⟨268, true, (128343/1000000)⟩, ⟨145, true, (342429/1000000)⟩, ⟨269, false, (565617/1000000)⟩, ⟨245, true, (346131/1000000)⟩, ⟨18, true, (420909/1000000)⟩, ⟨15, true, (313709/1000000)⟩, ⟨37, true, (366381/1000000)⟩, ⟨17, true, (127709/1000000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨129, false, (516080561453/1000000000000)⟩, ⟨128, false, (206062690767/250000000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨24, false, (9193938981/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 20, 22, 24, 25, 29, 32, 58, 59, 60, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 30, [7, 50, 43], ⟨24, true, (362869/1000000)⟩⟩, ⟨.polynomial 63, [10, 51, 5], ⟨34, true, (185147/500000)⟩⟩, ⟨.polynomial 75, [20, 13, 39], ⟨39, true, (554747/1000000)⟩⟩, ⟨.polynomial 34, [9, 44, 40], ⟨239, true, (438649/1000000)⟩⟩, ⟨.polynomial 76, [47, 12, 6], ⟨124, true, (26973/50000)⟩⟩, ⟨.polynomial 36, [10, 46, 32], ⟨269, true, (190511/500000)⟩⟩, ⟨.polynomial 41, [23], ⟨13, true, (313709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [33, 50, 57, 14, 26, 8, 41], ⟨167, true, (21853/200000)⟩⟩]
def state73 : List Endpoint := [⟨167, true, (21853/200000)⟩, ⟨13, true, (313709/1000000)⟩, ⟨269, true, (190511/500000)⟩, ⟨124, true, (26973/50000)⟩, ⟨239, true, (438649/1000000)⟩, ⟨39, true, (554747/1000000)⟩, ⟨34, true, (185147/500000)⟩, ⟨24, true, (362869/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [32, 10, 16, 51, 30, 28], ⟨169, false, (464031/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [32, 38, 21, 17, 24, 22, 45], ⟨456, true, (80199/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [24, 37, 51, 15, 50, 10], ⟨789, true, (142833/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [32, 11, 5, 23, 62, 27, 58], ⟨16, true, (235761/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [32, 40, 22, 46, 10, 5, 9], ⟨37, true, (366769/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 40, 41, 5, 26, 3, 48], ⟨457, true, (156497/1000000)⟩⟩, ⟨.polynomial 46, [2, 60, 43], ⟨18, true, (421761/1000000)⟩⟩, ⟨.polynomial 53, [1, 49, 47], ⟨145, true, (342497/1000000)⟩⟩]
def state74 : List Endpoint := [⟨145, true, (342497/1000000)⟩, ⟨18, true, (421761/1000000)⟩, ⟨457, true, (156497/1000000)⟩, ⟨37, true, (366769/1000000)⟩, ⟨16, true, (235761/1000000)⟩, ⟨789, true, (142833/1000000)⟩, ⟨456, true, (80199/500000)⟩, ⟨169, false, (464031/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨145, true, (342497/1000000)⟩, ⟨18, true, (421761/1000000)⟩, ⟨457, true, (156497/1000000)⟩, ⟨37, true, (366769/1000000)⟩, ⟨789, true, (142833/1000000)⟩, ⟨269, true, (190511/500000)⟩, ⟨124, true, (26973/50000)⟩, ⟨239, true, (438649/1000000)⟩, ⟨24, true, (362869/1000000)⟩, ⟨146, true, (176357/1000000)⟩, ⟨129, true, (27311/200000)⟩, ⟨149, false, (26082655743/50000000000)⟩, ⟨289, false, (875169/1000000)⟩, ⟨124, false, (429487501169/500000000000)⟩, ⟨49, false, (835353660781/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55195158821/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 5, 10, 11, 12, 15, 18, 19, 36, 37, 40, 41, 43, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 3, [8, 10, 34, 26, 13], ⟨29, true, (5313/40000)⟩⟩, ⟨.polynomial 69, [0, 5, 30, 26, 13], ⟨79, true, (3817/40000)⟩⟩, ⟨.polynomial 21, [23, 8, 27, 25, 9, 22, 13], ⟨237, true, (253097/1000000)⟩⟩, ⟨.polynomial 22, [18, 9, 28, 12, 8, 23, 14], ⟨267, true, (195543/1000000)⟩⟩, ⟨.polynomial 72, [12, 20, 30, 36, 3, 6, 18], ⟨257, true, (28509/200000)⟩⟩, ⟨.polynomial 75, [8, 3, 26], ⟨39, true, (277597/500000)⟩⟩, ⟨.polynomial 34, [3, 31, 27], ⟨239, true, (439097/1000000)⟩⟩, ⟨.polynomial 77, [2, 32, 23], ⟨259, true, (65709/200000)⟩⟩]
def state75 : List Endpoint := [⟨259, true, (65709/200000)⟩, ⟨239, true, (439097/1000000)⟩, ⟨39, true, (277597/500000)⟩, ⟨257, true, (28509/200000)⟩, ⟨267, true, (195543/1000000)⟩, ⟨237, true, (253097/1000000)⟩, ⟨79, true, (3817/40000)⟩, ⟨29, true, (5313/40000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 36, [4, 33, 23], ⟨269, true, (381543/1000000)⟩⟩, ⟨.polynomial 66, [9], ⟨134, false, (657503/1000000)⟩⟩]
def state76 : List Endpoint := [⟨134, false, (657503/1000000)⟩, ⟨269, true, (381543/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-277597/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-421761/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-439097/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-65709/200000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((657503/1000000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-381543/1000000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (277597/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((277597/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (421761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((421761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (439097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((439097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (65709/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((65709/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (657503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((657503/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (381543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((381543/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((64339/500000),(14049/31250)), ((125229/1000000),(204427/500000)), ((112863/200000),(105989/125000)), ((13289/31250),(740163/1000000)), ((533803/1000000),(105989/125000)), ((550439/1000000),(174263/200000)), ((506761/1000000),(105989/125000)), ((9109/40000),(560391/1000000)), ((109109/500000),(545889/1000000)), ((143771/250000),(422253/500000)), ((409609/500000),1), ((64339/500000),(57659/125000)), ((125229/1000000),(259703/500000)), ((822653/1000000),1)]

def box0 : Box := [((127543/1000000),(56337/125000)), ((62423/500000),(430031/1000000)), ((17471/31250),(106749/125000)), ((106263/250000),(152891/200000)), ((266431/500000),(106749/125000)), ((68663/125000),(872457/1000000)), ((97813/200000),(106749/125000)), ((27563/125000),(580497/1000000)), ((217831/1000000),(1373/2500)), ((113799/200000),(422819/500000)), ((818831/1000000),1), ((63753/500000),(97091/200000)), ((62423/500000),(26433/50000)), ((821523/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127543/1000000)⟩, ⟨1,1,true,(62423/500000)⟩, ⟨2,2,true,(17471/31250)⟩, ⟨3,11,false,(97091/200000)⟩, ⟨4,13,true,(821523/1000000)⟩, ⟨5,0,false,(56337/125000)⟩, ⟨5,5,true,(68663/125000)⟩, ⟨6,12,true,(62423/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127543/1000000),(56337/125000)), ((62423/500000),(82979/200000)), ((563943/1000000),(106749/125000)), ((106263/250000),(370583/500000)), ((266431/500000),(106749/125000)), ((68663/125000),(872457/1000000)), ((97813/200000),(848441/1000000)), ((27563/125000),(580497/1000000)), ((217831/1000000),(1373/2500)), ((113799/200000),(42279/50000)), ((409423/500000),1), ((63773/500000),(97091/200000)), ((62423/500000),(525447/1000000)), ((821523/1000000),1)]
def cutGroup1 : List Cut := [⟨7,11,true,(63773/500000)⟩, ⟨8,1,false,(82979/200000)⟩, ⟨8,2,true,(563943/1000000)⟩, ⟨9,10,true,(409423/500000)⟩, ⟨10,12,false,(525447/1000000)⟩, ⟨11,3,false,(370583/500000)⟩, ⟨12,6,false,(848441/1000000)⟩, ⟨13,9,false,(42279/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127543/1000000),(56337/125000)), ((62423/500000),(82979/200000)), ((563943/1000000),(848441/1000000)), ((106263/250000),(370583/500000)), ((266431/500000),(848441/1000000)), ((68663/125000),(217869/250000)), ((506389/1000000),(848441/1000000)), ((3446/15625),(580497/1000000)), ((108923/500000),(1373/2500)), ((35879/62500),(42279/50000)), ((409423/500000),1), ((63773/500000),(97091/200000)), ((125011/1000000),(525447/1000000)), ((821523/1000000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(35879/62500)⟩, ⟨15,7,true,(3446/15625)⟩, ⟨16,8,true,(108923/500000)⟩, ⟨17,6,true,(506389/1000000)⟩, ⟨18,2,false,(848441/1000000)⟩, ⟨19,4,false,(848441/1000000)⟩, ⟨20,5,false,(217869/250000)⟩, ⟨21,12,true,(125011/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64277/500000),(56337/125000)), ((125181/1000000),(82979/200000)), ((563943/1000000),(848441/1000000)), ((106287/250000),(370583/500000)), ((266527/500000),(848441/1000000)), ((68663/125000),(217869/250000)), ((506389/1000000),(848441/1000000)), ((3446/15625),(282589/500000)), ((108923/500000),(547589/1000000)), ((35879/62500),(42279/50000)), ((409423/500000),1), ((63773/500000),(231083/500000)), ((125011/1000000),(525447/1000000)), ((821523/1000000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(125011/1000000)⟩, ⟨23,3,true,(106287/250000)⟩, ⟨24,4,true,(266527/500000)⟩, ⟨25,8,false,(547589/1000000)⟩, ⟨26,7,false,(282589/500000)⟩, ⟨0,0,true,(64277/500000)⟩, ⟨1,1,true,(125181/1000000)⟩, ⟨3,11,false,(231083/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64277/500000),(89943/200000)), ((125181/1000000),(6396/15625)), ((282139/500000),(848441/1000000)), ((106287/250000),(370583/500000)), ((266527/500000),(848441/1000000)), ((110063/200000),(217869/250000)), ((506389/1000000),(848441/1000000)), ((3446/15625),(282589/500000)), ((108923/500000),(547589/1000000)), ((35879/62500),(42279/50000)), ((819181/1000000),1), ((16073/125000),(231083/500000)), ((125181/1000000),(525447/1000000)), ((102753/125000),1)]
def cutGroup4 : List Cut := [⟨4,13,true,(102753/125000)⟩, ⟨5,0,false,(89943/200000)⟩, ⟨5,5,true,(110063/200000)⟩, ⟨6,12,true,(125181/1000000)⟩, ⟨7,11,true,(16073/125000)⟩, ⟨8,1,false,(6396/15625)⟩, ⟨8,2,true,(282139/500000)⟩, ⟨9,10,true,(819181/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64277/500000),(89943/200000)), ((125181/1000000),(6396/15625)), ((282139/500000),(106023/125000)), ((106287/250000),(46267/62500)), ((266527/500000),(848441/1000000)), ((110063/200000),(108927/125000)), ((506389/1000000),(423981/500000)), ((221569/1000000),(282589/500000)), ((108923/500000),(547589/1000000)), ((287387/500000),(844793/1000000)), ((819181/1000000),1), ((16073/125000),(231083/500000)), ((125181/1000000),(64987/125000)), ((102753/125000),1)]
def cutGroup5 : List Cut := [⟨10,12,false,(64987/125000)⟩, ⟨27,2,false,(106023/125000)⟩, ⟨11,3,false,(46267/62500)⟩, ⟨28,5,false,(108927/125000)⟩, ⟨12,6,false,(423981/500000)⟩, ⟨13,9,false,(844793/1000000)⟩, ⟨14,9,true,(287387/500000)⟩, ⟨15,7,true,(221569/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12863/100000),(89943/200000)), ((125181/1000000),(6396/15625)), ((282139/500000),(847951/1000000)), ((106287/250000),(46267/62500)), ((266527/500000),(847951/1000000)), ((110063/200000),(108927/125000)), ((126681/250000),(423981/500000)), ((28413/125000),(282589/500000)), ((218181/1000000),(547589/1000000)), ((287387/500000),(844793/1000000)), ((819181/1000000),1), ((12863/100000),(231083/500000)), ((125181/1000000),(64987/125000)), ((102753/125000),1)]
def cutGroup6 : List Cut := [⟨29,7,true,(28413/125000)⟩, ⟨16,8,true,(218181/1000000)⟩, ⟨17,6,true,(126681/250000)⟩, ⟨30,4,false,(106023/125000)⟩, ⟨31,0,true,(12863/100000)⟩, ⟨32,11,true,(12863/100000)⟩, ⟨18,2,false,(847951/1000000)⟩, ⟨19,4,false,(847951/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64339/500000),(89943/200000)), ((62609/500000),(6396/15625)), ((282139/500000),(847951/1000000)), ((13289/31250),(46267/62500)), ((53377/100000),(847951/1000000)), ((110063/200000),(871329/1000000)), ((126681/250000),(423981/500000)), ((28413/125000),(560783/1000000)), ((218181/1000000),(546003/1000000)), ((287387/500000),(844793/1000000)), ((819181/1000000),1), ((12863/100000),(231083/500000)), ((62609/500000),(64987/125000)), ((102753/125000),1)]
def cutGroup7 : List Cut := [⟨20,5,false,(871329/1000000)⟩, ⟨21,12,true,(62609/500000)⟩, ⟨22,1,true,(62609/500000)⟩, ⟨23,3,true,(13289/31250)⟩, ⟨24,4,true,(53377/100000)⟩, ⟨25,8,false,(546003/1000000)⟩, ⟨26,7,false,(560783/1000000)⟩, ⟨0,0,true,(64339/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((64339/500000),(14049/31250)), ((62609/500000),(204427/500000)), ((112863/200000),(847951/1000000)), ((13289/31250),(46267/62500)), ((53377/100000),(847951/1000000)), ((550439/1000000),(871329/1000000)), ((126681/250000),(423981/500000)), ((28413/125000),(560783/1000000)), ((218181/1000000),(546003/1000000)), ((287387/500000),(844793/1000000)), ((409609/500000),1), ((64339/500000),(57659/125000)), ((62609/500000),(64987/125000)), ((822653/1000000),1)]
def cutGroup8 : List Cut := [⟨3,11,false,(57659/125000)⟩, ⟨4,13,true,(822653/1000000)⟩, ⟨5,0,false,(14049/31250)⟩, ⟨5,5,true,(550439/1000000)⟩, ⟨7,11,true,(64339/500000)⟩, ⟨8,1,false,(204427/500000)⟩, ⟨8,2,true,(112863/200000)⟩, ⟨9,10,true,(409609/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64339/500000),(14049/31250)), ((62609/500000),(204427/500000)), ((112863/200000),(847939/1000000)), ((13289/31250),(740163/1000000)), ((53377/100000),(847951/1000000)), ((550439/1000000),(871329/1000000)), ((126681/250000),(105989/125000)), ((9109/40000),(560783/1000000)), ((109109/500000),(546003/1000000)), ((143771/250000),(422253/500000)), ((409609/500000),1), ((64339/500000),(57659/125000)), ((62609/500000),(259703/500000)), ((822653/1000000),1)]
def cutGroup9 : List Cut := [⟨10,12,false,(259703/500000)⟩, ⟨27,2,false,(847939/1000000)⟩, ⟨11,3,false,(740163/1000000)⟩, ⟨12,6,false,(105989/125000)⟩, ⟨13,9,false,(422253/500000)⟩, ⟨14,9,true,(143771/250000)⟩, ⟨29,7,true,(9109/40000)⟩, ⟨16,8,true,(109109/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64339/500000),(14049/31250)), ((125229/1000000),(204427/500000)), ((112863/200000),(105989/125000)), ((13289/31250),(740163/1000000)), ((533803/1000000),(105989/125000)), ((550439/1000000),(174263/200000)), ((506761/1000000),(105989/125000)), ((9109/40000),(560783/1000000)), ((109109/500000),(546003/1000000)), ((143771/250000),(422253/500000)), ((409609/500000),1), ((64339/500000),(57659/125000)), ((125229/1000000),(259703/500000)), ((822653/1000000),1)]
def cutGroup10 : List Cut := [⟨17,6,true,(506761/1000000)⟩, ⟨30,4,false,(847939/1000000)⟩, ⟨18,2,false,(105989/125000)⟩, ⟨19,4,false,(105989/125000)⟩, ⟨20,5,false,(174263/200000)⟩, ⟨21,12,true,(125229/1000000)⟩, ⟨22,1,true,(125229/1000000)⟩, ⟨24,4,true,(533803/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,8,false,(545889/1000000)⟩, ⟨26,7,false,(560391/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  exact coordinate_bounds p hbox hs hstate76


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-4965023429/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-42233597841/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((6623322791/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-127445142497/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3013621301/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-23963729773/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-146998108323/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17255346849/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-18591141439/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-21597920257/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((229423971/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((57778645613/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-16924761159/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨389, false, (39888942337/62500000000)⟩, ⟨139, false, (333544742933/500000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨349, false, (380340105509/500000000000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨125, false, (79141182127/100000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (722683/1000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨18, false, (742637/1000000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (17399174691/25000000000)⟩, ⟨25, false, (9472506671/15625000000)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (6721617959/12500000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨345, true, (19011/125000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (249627079443/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7600825309/25000000000)⟩, ⟨37, true, (42233597841/250000000000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨34, true, (5920737991/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (257292978273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((257292978273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (69463993899/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((69463993899/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (39888942337/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((39888942337/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (333544742933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((333544742933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (105989/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((105989/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (380340105509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((380340105509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (28641803341/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((28641803341/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874771/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874771/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (12629490397/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((12629490397/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (819965725153/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((819965725153/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (79141182127/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((79141182127/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874771/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874771/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (53430685387/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((53430685387/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (722683/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((722683/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (435661/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((435661/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (742637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((742637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (435661/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((435661/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (78711352993/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((78711352993/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (83418283547/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((83418283547/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,4) true (17399174691/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((17399174691/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (9472506671/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((9472506671/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (56837892813/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((56837892813/100000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (6721617959/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-6721617959/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (55536006101/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-55536006101/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (19011/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-19011/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (249627079443/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-249627079443/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7600825309/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7600825309/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (42233597841/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-42233597841/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (8603090331/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-8603090331/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (5920737991/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5920737991/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,8,9⟩
def clause : Clause := [[(-1,[45, 89]), (-1,[48, 59]), (1,[49, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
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
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (-1,[46, 239]), (1,[26, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 8 2 4 6 9
def clause : Clause := [[(-1,[246, 789]), (1,[469, 278]), (-1,[269, 478]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.1
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 64, 39], ⟨39, true, (177467/500000)⟩⟩, ⟨.polynomial 1, [1, 36, 28], ⟨479, false, (164293/500000)⟩⟩, ⟨.polynomial 2, [83, 74, 81, 79, 24], ⟨13, true, (3977/31250)⟩⟩, ⟨.polynomial 3, [78, 66, 76, 73, 20], ⟨49, true, (41437/125000)⟩⟩, ⟨.polynomial 4, [84, 58, 83, 60, 16], ⟨29, true, (13231/125000)⟩⟩, ⟨.polynomial 5, [67, 61, 66, 62, 12], ⟨234, true, (103443/1000000)⟩⟩, ⟨.polynomial 6, [64, 57, 63, 59, 17], ⟨268, true, (103443/1000000)⟩⟩, ⟨.polynomial 7, [82, 65, 81, 67, 30], ⟨456, true, (95397/1000000)⟩⟩]
def state0 : List Endpoint := [⟨456, true, (95397/1000000)⟩, ⟨268, true, (103443/1000000)⟩, ⟨234, true, (103443/1000000)⟩, ⟨29, true, (13231/125000)⟩, ⟨49, true, (41437/125000)⟩, ⟨13, true, (3977/31250)⟩, ⟨479, false, (164293/500000)⟩, ⟨39, true, (177467/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 40, 64, 54, 13], ⟨248, true, (48747/500000)⟩⟩, ⟨.polynomial 9, [0, 45, 65, 46, 22], ⟨489, true, (106679/1000000)⟩⟩, ⟨.polynomial 10, [59, 47, 56, 48, 16], ⟨148, true, (73391/500000)⟩⟩, ⟨.polynomial 11, [88, 47, 81, 61, 31], ⟨359, true, (135707/1000000)⟩⟩, ⟨.polynomial 12, [91, 50, 84, 71, 22], ⟨14, true, (20879/100000)⟩⟩, ⟨.polynomial 13, [62, 44, 57, 48, 14], ⟨137, true, (164343/1000000)⟩⟩, ⟨.polynomial 14, [76, 4, 65, 60, 16], ⟨248, true, (1823/15625)⟩⟩, ⟨.polynomial 15, [10, 49, 82, 71, 34], ⟨129, true, (112773/1000000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (112773/1000000)⟩, ⟨248, true, (1823/15625)⟩, ⟨137, true, (164343/1000000)⟩, ⟨14, true, (20879/100000)⟩, ⟨359, true, (135707/1000000)⟩, ⟨148, true, (73391/500000)⟩, ⟨489, true, (106679/1000000)⟩, ⟨248, true, (48747/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 6, 79, 52, 35], ⟨589, true, (113051/1000000)⟩⟩, ⟨.polynomial 17, [73, 56, 69, 62, 31], ⟨479, true, (31303/250000)⟩⟩, ⟨.polynomial 18, [59, 98, 83, 12, 17, 76, 29], ⟨36, true, (100387/1000000)⟩⟩, ⟨.polynomial 19, [48, 75, 45, 77, 47, 4, 31], ⟨689, true, (5757/40000)⟩⟩, ⟨.polynomial 20, [49, 76, 53, 4, 9, 73, 27], ⟨146, true, (26517/200000)⟩⟩, ⟨.polynomial 21, [50, 20, 87, 64, 89, 62, 23], ⟨16, true, (13303/100000)⟩⟩, ⟨.polynomial 22, [60, 61, 53, 67, 57, 10, 25], ⟨457, true, (9671/100000)⟩⟩, ⟨.polynomial 23, [47, 10, 87, 2, 88, 58, 23], ⟨67, true, (112119/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (112119/1000000)⟩, ⟨457, true, (9671/100000)⟩, ⟨16, true, (13303/100000)⟩, ⟨146, true, (26517/200000)⟩, ⟨689, true, (5757/40000)⟩, ⟨36, true, (100387/1000000)⟩, ⟨479, true, (31303/250000)⟩, ⟨589, true, (113051/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [63, 83, 76, 73, 85, 59, 24], ⟨237, true, (220947/1000000)⟩⟩, ⟨.polynomial 25, [49, 84, 77, 4, 78, 60, 25], ⟨267, true, (164613/1000000)⟩⟩, ⟨.polynomial 26, [103, 61, 98, 73, 23, 3, 30], ⟨47, true, (41677/250000)⟩⟩, ⟨.polynomial 27, [100, 55, 17, 5, 23, 56, 42], ⟨146, true, (70503/500000)⟩⟩, ⟨.polynomial 28, [101, 55, 18, 97, 91, 63, 47], ⟨178, true, (120369/1000000)⟩⟩, ⟨.polynomial 29, [14, 53, 19, 3, 85, 54, 36], ⟨467, true, (5313/50000)⟩⟩, ⟨.polynomial 30, [110, 54, 88, 94, 104, 82, 28], ⟨26, true, (131609/1000000)⟩⟩, ⟨.polynomial 31, [90, 55, 3, 83, 89, 58, 29], ⟨126, true, (41507/200000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (41507/200000)⟩, ⟨26, true, (131609/1000000)⟩, ⟨467, true, (5313/50000)⟩, ⟨178, true, (120369/1000000)⟩, ⟨146, true, (70503/500000)⟩, ⟨47, true, (41677/250000)⟩, ⟨267, true, (164613/1000000)⟩, ⟨237, true, (220947/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, true, (41507/200000)⟩, ⟨26, true, (131609/1000000)⟩, ⟨467, true, (5313/50000)⟩, ⟨178, true, (120369/1000000)⟩, ⟨146, true, (70503/500000)⟩, ⟨47, true, (41677/250000)⟩, ⟨267, true, (164613/1000000)⟩, ⟨237, true, (220947/1000000)⟩, ⟨67, true, (112119/1000000)⟩, ⟨457, true, (9671/100000)⟩, ⟨16, true, (13303/100000)⟩, ⟨689, true, (5757/40000)⟩, ⟨36, true, (100387/1000000)⟩, ⟨479, true, (31303/250000)⟩, ⟨589, true, (113051/1000000)⟩, ⟨129, true, (112773/1000000)⟩, ⟨137, true, (164343/1000000)⟩, ⟨148, true, (73391/500000)⟩, ⟨489, true, (106679/1000000)⟩, ⟨456, true, (95397/1000000)⟩, ⟨268, true, (103443/1000000)⟩, ⟨234, true, (103443/1000000)⟩, ⟨29, true, (13231/125000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨349, false, (380340105509/500000000000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨239, false, (722683/1000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨18, false, (742637/1000000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (17399174691/25000000000)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (249627079443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7600825309/25000000000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨34, true, (5920737991/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 21, 22, 24, 25, 26, 27, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 61, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 78, 80, 81, 83, 84, 87, 88, 90, 91, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [1, 75, 63], ⟨24, true, (317609/1000000)⟩⟩, ⟨.polynomial 33, [6, 68, 14], ⟨49, true, (9623/25000)⟩⟩, ⟨.polynomial 34, [12, 70, 47], ⟨18, true, (31903/100000)⟩⟩, ⟨.polynomial 35, [11, 70, 45], ⟨69, true, (298119/1000000)⟩⟩, ⟨.polynomial 36, [11, 64, 56], ⟨239, true, (406947/1000000)⟩⟩, ⟨.polynomial 37, [68, 66, 24], ⟨245, true, (281397/1000000)⟩⟩, ⟨.polynomial 38, [69, 12, 8], ⟨247, true, (363873/1000000)⟩⟩, ⟨.polynomial 39, [13, 27, 50], ⟨278, true, (11283/31250)⟩⟩]
def state4 : List Endpoint := [⟨278, true, (11283/31250)⟩, ⟨247, true, (363873/1000000)⟩, ⟨245, true, (281397/1000000)⟩, ⟨239, true, (406947/1000000)⟩, ⟨69, true, (298119/1000000)⟩, ⟨18, true, (31903/100000)⟩, ⟨49, true, (9623/25000)⟩, ⟨24, true, (317609/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [14, 68, 50], ⟨269, true, (350613/1000000)⟩⟩, ⟨.polynomial 41, [25, 61, 53], ⟨139, true, (350343/1000000)⟩⟩, ⟨.polynomial 42, [19, 59, 57], ⟨145, true, (28271/100000)⟩⟩, ⟨.polynomial 43, [60, 24, 55], ⟨149, true, (77803/250000)⟩⟩, ⟨.polynomial 44, [86, 53], ⟨248, true, (123987/1000000)⟩⟩, ⟨.polynomial 45, [86], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [55, 77, 89, 15, 36, 45], ⟨269, false, (571187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 78, 90, 16, 13, 77], ⟨469, true, (22067/125000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (22067/125000)⟩, ⟨269, false, (571187/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, true, (77803/250000)⟩, ⟨145, true, (28271/100000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨269, true, (350613/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [56, 73, 91, 28, 86, 32, 65], ⟨167, true, (102533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [54, 64, 87, 89, 91, 68, 34], ⟨478, true, (128413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [53, 63, 86, 28, 94, 7, 69], ⟨456, true, (8949/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [54, 64, 87, 29, 24, 68, 1], ⟨467, true, (54287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,4, true⟩, [53, 72, 80, 27, 41, 51], ⟨247, false, (159079/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [54, 73, 81, 28, 86, 49], ⟨278, false, (31883/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 26, 22, 85, 51, 45], ⟨169, false, (91411/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [2, 3, 29, 86, 88, 79, 76], ⟨368, true, (15023/125000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (15023/125000)⟩, ⟨169, false, (91411/200000)⟩, ⟨278, false, (31883/50000)⟩, ⟨247, false, (159079/250000)⟩, ⟨467, true, (54287/500000)⟩, ⟨456, true, (8949/62500)⟩, ⟨478, true, (128413/1000000)⟩, ⟨167, true, (102533/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [55, 8, 15, 87, 23, 46], ⟨26, true, (17319/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [56, 9, 16, 88, 89, 40], ⟨126, true, (212093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [57, 10, 17, 89, 13, 85], ⟨268, true, (30869/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [58, 11, 18, 90, 58], ⟨469, false, (215579/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [58, 73, 1, 2, 21, 77, 10], ⟨467, true, (66441/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [59, 74, 2, 3, 91, 17, 47], ⟨469, true, (51023/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 72, 90, 36, 24, 11, 80], ⟨457, true, (26369/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 73, 91, 37, 93, 1], ⟨479, true, (73113/500000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (73113/500000)⟩, ⟨457, true, (26369/200000)⟩, ⟨469, true, (51023/250000)⟩, ⟨467, true, (66441/500000)⟩, ⟨469, false, (215579/500000)⟩, ⟨268, true, (30869/250000)⟩, ⟨126, true, (212093/1000000)⟩, ⟨26, true, (17319/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨479, true, (73113/500000)⟩, ⟨457, true, (26369/200000)⟩, ⟨469, true, (51023/250000)⟩, ⟨467, true, (66441/500000)⟩, ⟨469, false, (215579/500000)⟩, ⟨268, true, (30869/250000)⟩, ⟨26, true, (17319/125000)⟩, ⟨368, true, (15023/125000)⟩, ⟨169, false, (91411/200000)⟩, ⟨278, false, (31883/50000)⟩, ⟨456, true, (8949/62500)⟩, ⟨167, true, (102533/1000000)⟩, ⟨269, false, (571187/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨145, true, (28271/100000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨269, true, (350613/1000000)⟩, ⟨278, true, (11283/31250)⟩, ⟨239, true, (406947/1000000)⟩, ⟨69, true, (298119/1000000)⟩, ⟨18, true, (31903/100000)⟩, ⟨178, true, (120369/1000000)⟩, ⟨47, true, (41677/250000)⟩, ⟨267, true, (164613/1000000)⟩, ⟨689, true, (5757/40000)⟩, ⟨589, true, (113051/1000000)⟩, ⟨129, true, (112773/1000000)⟩, ⟨137, true, (164343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨349, false, (380340105509/500000000000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨18, false, (742637/1000000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (17399174691/25000000000)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (249627079443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨34, true, (5920737991/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 35, 37, 38, 43, 46, 47, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 109, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [12, 47, 63, 24, 62, 25], ⟨789, true, (136429/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [35, 26, 18, 6, 80, 22, 73], ⟨16, true, (91797/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [36, 1, 65, 20, 81, 23, 74], ⟨17, true, (11703/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [37, 2, 66, 21, 17, 40], ⟨247, false, (632161/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 55, 57, 5, 82, 81, 17], ⟨37, true, (327303/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [34, 53, 5, 58, 81, 3, 25], ⟨67, true, (77907/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [35, 54, 6, 59, 58, 55, 31], ⟨678, true, (102203/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 54, 55, 18, 22, 17, 61], ⟨457, true, (35453/250000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (35453/250000)⟩, ⟨678, true, (102203/1000000)⟩, ⟨67, true, (77907/500000)⟩, ⟨37, true, (327303/1000000)⟩, ⟨247, false, (632161/1000000)⟩, ⟨17, true, (11703/100000)⟩, ⟨16, true, (91797/500000)⟩, ⟨789, true, (136429/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [83, 48], ⟨148, true, (83489/500000)⟩⟩, ⟨.polynomial 47, [15, 85, 75], ⟨24, true, (40569/125000)⟩⟩, ⟨.polynomial 0, [5, 80, 66], ⟨39, true, (513303/1000000)⟩⟩, ⟨.polynomial 48, [34, 81, 11], ⟨49, true, (202967/500000)⟩⟩, ⟨.polynomial 49, [86, 9, 63], ⟨15, true, (30303/100000)⟩⟩, ⟨.polynomial 50, [11, 84, 62], ⟨18, true, (184797/500000)⟩⟩, ⟨.polynomial 51, [8, 84, 61], ⟨69, true, (170907/500000)⟩⟩, ⟨.polynomial 52, [81, 79, 25], ⟨245, true, (10287/31250)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (10287/31250)⟩, ⟨69, true, (170907/500000)⟩, ⟨18, true, (184797/500000)⟩, ⟨15, true, (30303/100000)⟩, ⟨49, true, (202967/500000)⟩, ⟨39, true, (513303/1000000)⟩, ⟨24, true, (40569/125000)⟩, ⟨148, true, (83489/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [76, 74, 19], ⟨347, true, (159441/500000)⟩⟩, ⟨.polynomial 54, [75, 24, 10], ⟨378, true, (315387/1000000)⟩⟩, ⟨.polynomial 55, [25, 75, 43], ⟨389, true, (357109/1000000)⟩⟩, ⟨.polynomial 56, [11, 72, 70], ⟨145, true, (81953/250000)⟩⟩, ⟨.polynomial 1, [73, 20, 68], ⟨149, true, (166113/500000)⟩⟩, ⟨.polynomial 57, [32, 69, 68], ⟨169, true, (288533/1000000)⟩⟩, ⟨.polynomial 58, [44, 70, 21], ⟨189, true, (174899/500000)⟩⟩, ⟨.polynomial 4, [13, 50, 102, 88, 61], ⟨29, true, (11831/100000)⟩⟩]
def state10 : List Endpoint := [⟨29, true, (11831/100000)⟩, ⟨189, true, (174899/500000)⟩, ⟨169, true, (288533/1000000)⟩, ⟨149, true, (166113/500000)⟩, ⟨145, true, (81953/250000)⟩, ⟨389, true, (357109/1000000)⟩, ⟨378, true, (315387/1000000)⟩, ⟨347, true, (159441/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [37, 4, 11, 85, 55], ⟨14, true, (53329/200000)⟩⟩, ⟨.polynomial 60, [101, 42, 10, 91, 29], ⟨26, true, (29871/200000)⟩⟩, ⟨.polynomial 61, [101, 52, 95, 81, 67], ⟨489, true, (1723/15625)⟩⟩, ⟨.polynomial 15, [3, 6, 99, 92, 70], ⟨129, true, (12449/100000)⟩⟩, ⟨.polynomial 16, [101, 1, 97, 82, 71], ⟨589, true, (28563/250000)⟩⟩, ⟨.polynomial 62, [97, 14, 10, 3, 48, 100, 63], ⟨36, true, (70287/500000)⟩⟩, ⟨.polynomial 19, [79, 95, 7, 96, 8, 44, 68], ⟨689, true, (155397/1000000)⟩⟩, ⟨.polynomial 63, [17, 48, 8, 5, 103, 36, 70], ⟨126, true, (11093/50000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (11093/50000)⟩, ⟨689, true, (155397/1000000)⟩, ⟨36, true, (70287/500000)⟩, ⟨589, true, (28563/250000)⟩, ⟨129, true, (12449/100000)⟩, ⟨489, true, (1723/15625)⟩, ⟨26, true, (29871/200000)⟩, ⟨14, true, (53329/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [81, 97, 84, 4, 23, 49, 66], ⟨146, true, (76971/500000)⟩⟩, ⟨.polynomial 64, [23, 90, 99, 22, 109, 52, 65], ⟨26, true, (38047/250000)⟩⟩, ⟨.polynomial 24, [90, 101, 97, 95, 53, 87, 63], ⟨237, true, (24407/100000)⟩⟩, ⟨.polynomial 25, [82, 102, 98, 2, 52, 88, 64], ⟨267, true, (22677/125000)⟩⟩, ⟨.polynomial 65, [104, 38, 17, 102, 55, 88, 70], ⟨346, true, (102927/1000000)⟩⟩, ⟨.polynomial 26, [114, 90, 24, 20, 50, 29, 68], ⟨47, true, (44203/200000)⟩⟩, ⟨.polynomial 27, [113, 16, 11, 36, 26, 87, 77], ⟨146, true, (158951/1000000)⟩⟩, ⟨.polynomial 28, [114, 87, 12, 36, 108, 92, 82], ⟨178, true, (61973/500000)⟩⟩]
def state12 : List Endpoint := [⟨178, true, (61973/500000)⟩, ⟨146, true, (158951/1000000)⟩, ⟨47, true, (44203/200000)⟩, ⟨346, true, (102927/1000000)⟩, ⟨267, true, (22677/125000)⟩, ⟨237, true, (24407/100000)⟩, ⟨26, true, (38047/250000)⟩, ⟨146, true, (76971/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨178, true, (61973/500000)⟩, ⟨146, true, (158951/1000000)⟩, ⟨47, true, (44203/200000)⟩, ⟨346, true, (102927/1000000)⟩, ⟨267, true, (22677/125000)⟩, ⟨237, true, (24407/100000)⟩, ⟨26, true, (38047/250000)⟩, ⟨126, true, (11093/50000)⟩, ⟨689, true, (155397/1000000)⟩, ⟨36, true, (70287/500000)⟩, ⟨589, true, (28563/250000)⟩, ⟨489, true, (1723/15625)⟩, ⟨14, true, (53329/200000)⟩, ⟨29, true, (11831/100000)⟩, ⟨169, true, (288533/1000000)⟩, ⟨149, true, (166113/500000)⟩, ⟨145, true, (81953/250000)⟩, ⟨378, true, (315387/1000000)⟩, ⟨245, true, (10287/31250)⟩, ⟨69, true, (170907/500000)⟩, ⟨18, true, (184797/500000)⟩, ⟨15, true, (30303/100000)⟩, ⟨148, true, (83489/500000)⟩, ⟨678, true, (102203/1000000)⟩, ⟨247, false, (632161/1000000)⟩, ⟨17, true, (11703/100000)⟩, ⟨469, true, (51023/250000)⟩, ⟨467, true, (66441/500000)⟩, ⟨268, true, (30869/250000)⟩, ⟨278, false, (31883/50000)⟩, ⟨269, false, (571187/1000000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨137, true, (164343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (17399174691/25000000000)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (249627079443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 31, 33, 36, 37, 42, 43, 45, 49, 52, 54, 56, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [6, 78, 68], ⟨24, true, (84547/250000)⟩⟩, ⟨.polynomial 66, [10, 79, 4], ⟨34, true, (336501/1000000)⟩⟩, ⟨.polynomial 36, [7, 67, 61], ⟨239, true, (43007/100000)⟩⟩, ⟨.polynomial 38, [71, 7, 30], ⟨247, true, (203649/500000)⟩⟩, ⟨.polynomial 39, [8, 32, 27], ⟨278, true, (81419/200000)⟩⟩, ⟨.polynomial 40, [9, 70, 55], ⟨269, true, (45927/125000)⟩⟩, ⟨.polynomial 67, [20, 36], ⟨129, true, (15929/125000)⟩⟩, ⟨.polynomial 45, [28], ⟨13, true, (30303/100000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (30303/100000)⟩, ⟨129, true, (15929/125000)⟩, ⟨269, true, (45927/125000)⟩, ⟨278, true, (81419/200000)⟩, ⟨247, true, (203649/500000)⟩, ⟨239, true, (43007/100000)⟩, ⟨34, true, (336501/1000000)⟩, ⟨24, true, (84547/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [24], ⟨134, false, (168047/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [58, 77, 87, 15, 22, 50], ⟨269, false, (142287/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [58, 13, 88, 19, 35, 43, 66], ⟨167, true, (106087/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 65, 36, 87, 88, 69, 33], ⟨478, true, (32849/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 13, 19, 80, 51, 46], ⟨169, false, (228429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 40, 17, 81, 83, 75, 30], ⟨368, true, (31429/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [55, 40, 8, 82, 13, 27], ⟨26, true, (154621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [56, 41, 9, 83, 84, 8], ⟨126, true, (223241/1000000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (223241/1000000)⟩, ⟨26, true, (154621/1000000)⟩, ⟨368, true, (31429/250000)⟩, ⟨169, false, (228429/500000)⟩, ⟨478, true, (32849/250000)⟩, ⟨167, true, (106087/1000000)⟩, ⟨269, false, (142287/250000)⟩, ⟨134, false, (168047/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [57, 42, 10, 84, 47, 80], ⟨268, true, (125857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [58, 43, 11, 85, 58], ⟨469, false, (82871/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [58, 70, 1, 2, 36, 34, 76], ⟨456, true, (155829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [59, 71, 2, 3, 15, 75, 7], ⟨467, true, (139101/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [60, 72, 3, 4, 87, 35, 31], ⟨469, true, (42109/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [11, 71, 86, 25, 20, 99, 67], ⟨47, false, (61389/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [12, 72, 87, 26, 40, 3, 79], ⟨457, true, (141859/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 73, 88, 27, 90, 2], ⟨479, true, (36951/250000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (36951/250000)⟩, ⟨457, true, (141859/1000000)⟩, ⟨47, false, (61389/125000)⟩, ⟨469, true, (42109/200000)⟩, ⟨467, true, (139101/1000000)⟩, ⟨456, true, (155829/1000000)⟩, ⟨469, false, (82871/200000)⟩, ⟨268, true, (125857/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [14, 74, 89, 28, 88, 32], ⟨789, true, (138793/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [54, 48, 8, 29, 92, 1, 36], ⟨469, true, (105619/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 34, 20, 9, 106, 46, 100], ⟨16, true, (209173/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [65, 2, 92, 22, 107, 47, 101], ⟨17, true, (24481/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [66, 3, 93, 23, 59, 69], ⟨247, false, (629797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 83, 85, 6, 27, 108, 21], ⟨37, true, (175031/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 84, 86, 7, 67, 21], ⟨347, false, (65487/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [65, 82, 7, 87, 109, 4, 50], ⟨67, true, (34267/200000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (34267/200000)⟩, ⟨347, false, (65487/125000)⟩, ⟨37, true, (175031/500000)⟩, ⟨247, false, (629797/1000000)⟩, ⟨17, true, (24481/200000)⟩, ⟨16, true, (209173/1000000)⟩, ⟨469, true, (105619/500000)⟩, ⟨789, true, (138793/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 83, 8, 88, 87, 84, 40], ⟨678, true, (26069/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [20, 83, 84, 22, 49, 14, 90], ⟨457, true, (153589/1000000)⟩⟩, ⟨.polynomial 47, [19, 112, 102], ⟨24, true, (340621/1000000)⟩⟩, ⟨.polynomial 48, [37, 107, 11], ⟨49, true, (461819/1000000)⟩⟩, ⟨.polynomial 49, [112, 8, 90], ⟨15, true, (61681/200000)⟩⟩, ⟨.polynomial 50, [10, 110, 89], ⟨18, true, (395173/1000000)⟩⟩, ⟨.polynomial 51, [6, 110, 88], ⟨69, true, (71467/200000)⟩⟩, ⟨.polynomial 52, [107, 105, 20], ⟨245, true, (341829/1000000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (341829/1000000)⟩, ⟨69, true, (71467/200000)⟩, ⟨18, true, (395173/1000000)⟩, ⟨15, true, (61681/200000)⟩, ⟨49, true, (461819/1000000)⟩, ⟨24, true, (340621/1000000)⟩, ⟨457, true, (153589/1000000)⟩, ⟨678, true, (26069/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨245, true, (341829/1000000)⟩, ⟨69, true, (71467/200000)⟩, ⟨18, true, (395173/1000000)⟩, ⟨15, true, (61681/200000)⟩, ⟨49, true, (461819/1000000)⟩, ⟨24, true, (340621/1000000)⟩, ⟨457, true, (153589/1000000)⟩, ⟨678, true, (26069/250000)⟩, ⟨67, true, (34267/200000)⟩, ⟨347, false, (65487/125000)⟩, ⟨37, true, (175031/500000)⟩, ⟨247, false, (629797/1000000)⟩, ⟨17, true, (24481/200000)⟩, ⟨16, true, (209173/1000000)⟩, ⟨469, true, (105619/500000)⟩, ⟨789, true, (138793/1000000)⟩, ⟨479, true, (36951/250000)⟩, ⟨47, false, (61389/125000)⟩, ⟨467, true, (139101/1000000)⟩, ⟨469, false, (82871/200000)⟩, ⟨268, true, (125857/1000000)⟩, ⟨368, true, (31429/250000)⟩, ⟨167, true, (106087/1000000)⟩, ⟨269, false, (142287/250000)⟩, ⟨134, false, (168047/250000)⟩, ⟨13, true, (30303/100000)⟩, ⟨129, true, (15929/125000)⟩, ⟨269, true, (45927/125000)⟩, ⟨239, true, (43007/100000)⟩, ⟨178, true, (61973/500000)⟩, ⟨346, true, (102927/1000000)⟩, ⟨267, true, (22677/125000)⟩, ⟨237, true, (24407/100000)⟩, ⟨689, true, (155397/1000000)⟩, ⟨589, true, (28563/250000)⟩, ⟨14, true, (53329/200000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (249627079443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 26, 29, 30, 31, 32, 33, 34, 37, 40, 43, 44, 45, 48, 50, 52, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 69, [72, 31, 18], ⟨247, true, (413517/1000000)⟩⟩, ⟨.polynomial 53, [31, 66, 19], ⟨347, true, (83757/250000)⟩⟩, ⟨.polynomial 70, [32, 66, 16], ⟨349, true, (81433/200000)⟩⟩, ⟨.polynomial 54, [68, 24, 10], ⟨378, true, (20187/62500)⟩⟩, ⟨.polynomial 55, [25, 68, 37], ⟨389, true, (374113/1000000)⟩⟩, ⟨.polynomial 56, [11, 65, 63], ⟨145, true, (339589/1000000)⟩⟩, ⟨.polynomial 1, [66, 22, 61], ⟨149, true, (83451/250000)⟩⟩, ⟨.polynomial 57, [29, 62, 61], ⟨169, true, (292087/1000000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (292087/1000000)⟩, ⟨149, true, (83451/250000)⟩, ⟨145, true, (339589/1000000)⟩, ⟨389, true, (374113/1000000)⟩, ⟨378, true, (20187/62500)⟩, ⟨349, true, (81433/200000)⟩, ⟨347, true, (83757/250000)⟩, ⟨247, true, (413517/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [37, 63, 23], ⟨189, true, (355739/1000000)⟩⟩, ⟨.polynomial 4, [14, 35, 92, 80, 56], ⟨29, true, (126271/1000000)⟩⟩, ⟨.polynomial 71, [45, 72, 90, 4, 62], ⟨148, true, (173251/1000000)⟩⟩, ⟨.polynomial 59, [36, 5, 14, 78, 52], ⟨14, true, (282961/1000000)⟩⟩, ⟨.polynomial 60, [93, 39, 13, 84, 31], ⟨26, true, (81333/500000)⟩⟩, ⟨.polynomial 61, [93, 47, 88, 75, 62], ⟨489, true, (110657/1000000)⟩⟩, ⟨.polynomial 15, [4, 7, 91, 85, 65], ⟨129, true, (127899/1000000)⟩⟩, ⟨.polynomial 72, [5, 30, 90, 84, 58], ⟨79, true, (11727/125000)⟩⟩]
def state19 : List Endpoint := [⟨79, true, (11727/125000)⟩, ⟨129, true, (127899/1000000)⟩, ⟨489, true, (110657/1000000)⟩, ⟨26, true, (81333/500000)⟩, ⟨14, true, (282961/1000000)⟩, ⟨148, true, (173251/1000000)⟩, ⟨29, true, (126271/1000000)⟩, ⟨189, true, (355739/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [94, 2, 91, 77, 67], ⟨589, true, (114381/1000000)⟩⟩, ⟨.polynomial 73, [88, 71, 86, 31, 40], ⟨479, true, (147917/1000000)⟩⟩, ⟨.polynomial 62, [92, 19, 13, 5, 46, 94, 61], ⟨36, true, (153279/1000000)⟩⟩, ⟨.polynomial 63, [21, 46, 10, 6, 96, 39, 67], ⟨126, true, (3081/12500)⟩⟩, ⟨.polynomial 20, [76, 91, 79, 5, 9, 47, 63], ⟨146, true, (80073/500000)⟩⟩, ⟨.polynomial 74, [26, 86, 93, 31, 102, 53, 30], ⟨26, true, (165933/1000000)⟩⟩, ⟨.polynomial 24, [85, 95, 91, 89, 50, 82, 61], ⟨237, true, (248249/1000000)⟩⟩, ⟨.polynomial 25, [77, 96, 92, 2, 50, 83, 62], ⟨267, true, (92787/500000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (92787/500000)⟩, ⟨237, true, (248249/1000000)⟩, ⟨26, true, (165933/1000000)⟩, ⟨146, true, (80073/500000)⟩, ⟨126, true, (3081/12500)⟩, ⟨36, true, (153279/1000000)⟩, ⟨479, true, (147917/1000000)⟩, ⟨589, true, (114381/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [98, 38, 19, 96, 52, 83, 67], ⟨346, true, (6747/62500)⟩⟩, ⟨.polynomial 75, [108, 7, 102, 24, 15, 85, 42], ⟨129, true, (32557/250000)⟩⟩, ⟨.polynomial 26, [108, 86, 29, 24, 51, 32, 67], ⟨47, true, (237137/1000000)⟩⟩, ⟨.polynomial 76, [32, 84, 98, 106, 17, 33, 78], ⟨257, true, (27719/200000)⟩⟩, ⟨.polynomial 27, [108, 20, 14, 41, 32, 84, 76], ⟨146, true, (169383/1000000)⟩⟩, ⟨.polynomial 77, [34, 84, 100, 41, 19, 89, 80], ⟨127, true, (153887/1000000)⟩⟩, ⟨.polynomial 28, [110, 85, 16, 42, 105, 90, 81], ⟨178, true, (124713/1000000)⟩⟩, ⟨.polynomial 78, [24, 52, 69, 90, 28, 87, 55], ⟨689, true, (83617/500000)⟩⟩]
def state21 : List Endpoint := [⟨689, true, (83617/500000)⟩, ⟨178, true, (124713/1000000)⟩, ⟨127, true, (153887/1000000)⟩, ⟨146, true, (169383/1000000)⟩, ⟨257, true, (27719/200000)⟩, ⟨47, true, (237137/1000000)⟩, ⟨129, true, (32557/250000)⟩, ⟨346, true, (6747/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨689, true, (83617/500000)⟩, ⟨178, true, (124713/1000000)⟩, ⟨127, true, (153887/1000000)⟩, ⟨146, true, (169383/1000000)⟩, ⟨257, true, (27719/200000)⟩, ⟨47, true, (237137/1000000)⟩, ⟨129, true, (32557/250000)⟩, ⟨346, true, (6747/62500)⟩, ⟨267, true, (92787/500000)⟩, ⟨237, true, (248249/1000000)⟩, ⟨26, true, (165933/1000000)⟩, ⟨126, true, (3081/12500)⟩, ⟨36, true, (153279/1000000)⟩, ⟨479, true, (147917/1000000)⟩, ⟨589, true, (114381/1000000)⟩, ⟨79, true, (11727/125000)⟩, ⟨489, true, (110657/1000000)⟩, ⟨14, true, (282961/1000000)⟩, ⟨148, true, (173251/1000000)⟩, ⟨29, true, (126271/1000000)⟩, ⟨145, true, (339589/1000000)⟩, ⟨378, true, (20187/62500)⟩, ⟨245, true, (341829/1000000)⟩, ⟨18, true, (395173/1000000)⟩, ⟨15, true, (61681/200000)⟩, ⟨457, true, (153589/1000000)⟩, ⟨678, true, (26069/250000)⟩, ⟨67, true, (34267/200000)⟩, ⟨37, true, (175031/500000)⟩, ⟨247, false, (629797/1000000)⟩, ⟨17, true, (24481/200000)⟩, ⟨469, true, (105619/500000)⟩, ⟨467, true, (139101/1000000)⟩, ⟨268, true, (125857/1000000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 26, 28, 32, 34, 35, 38, 39, 40, 42, 43, 44, 46, 50, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [10, 77, 70], ⟨24, true, (351933/1000000)⟩⟩, ⟨.polynomial 66, [13, 78, 8], ⟨34, true, (354231/1000000)⟩⟩, ⟨.polynomial 79, [30, 17, 63], ⟨39, true, (268439/500000)⟩⟩, ⟨.polynomial 35, [30, 18, 55], ⟨69, true, (358151/1000000)⟩⟩, ⟨.polynomial 36, [13, 71, 65], ⟨239, true, (434249/1000000)⟩⟩, ⟨.polynomial 80, [75, 16, 8], ⟨124, true, (508863/1000000)⟩⟩, ⟨.polynomial 38, [76, 14, 38], ⟨247, true, (16707/40000)⟩⟩, ⟨.polynomial 81, [11, 74, 62], ⟨259, true, (64919/200000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (64919/200000)⟩, ⟨247, true, (16707/40000)⟩, ⟨124, true, (508863/1000000)⟩, ⟨239, true, (434249/1000000)⟩, ⟨69, true, (358151/1000000)⟩, ⟨39, true, (268439/500000)⟩, ⟨34, true, (354231/1000000)⟩, ⟨24, true, (351933/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [16, 41, 34], ⟨278, true, (415707/1000000)⟩⟩, ⟨.polynomial 40, [17, 76, 61], ⟨269, true, (185787/500000)⟩⟩, ⟨.polynomial 43, [68, 23, 63], ⟨149, true, (333917/1000000)⟩⟩, ⟨.polynomial 45, [35], ⟨13, true, (61681/200000)⟩⟩, ⟨.polynomial 68, [32], ⟨134, false, (660411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [64, 83, 90, 23, 32, 57], ⟨269, false, (113569/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [65, 84, 91, 24, 44, 16, 72], ⟨167, true, (107773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 71, 45, 90, 91, 75, 33], ⟨478, true, (132323/1000000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (132323/1000000)⟩, ⟨167, true, (107773/1000000)⟩, ⟨269, false, (113569/200000)⟩, ⟨134, false, (660411/1000000)⟩, ⟨13, true, (61681/200000)⟩, ⟨149, true, (333917/1000000)⟩, ⟨269, true, (185787/500000)⟩, ⟨278, true, (415707/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [61, 19, 27, 86, 58, 53], ⟨169, false, (456743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [46, 49, 25, 87, 88, 81, 38], ⟨368, true, (63481/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [62, 49, 8, 88, 53, 84], ⟨268, true, (126447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [63, 50, 9, 89, 63], ⟨469, false, (410197/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 74, 1, 31, 42, 40, 80], ⟨456, true, (9953/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 75, 2, 32, 14, 79, 5], ⟨467, true, (35411/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [65, 76, 3, 33, 91, 11, 38], ⟨469, true, (13203/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [9, 75, 90, 31, 22, 100, 72], ⟨47, false, (488073/1000000)⟩⟩]
def state24 : List Endpoint := [⟨47, false, (488073/1000000)⟩, ⟨469, true, (13203/62500)⟩, ⟨467, true, (35411/250000)⟩, ⟨456, true, (9953/62500)⟩, ⟨469, false, (410197/1000000)⟩, ⟨268, true, (126447/1000000)⟩, ⟨368, true, (63481/500000)⟩, ⟨169, false, (456743/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [10, 76, 91, 32, 93, 1], ⟨479, true, (74129/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [11, 77, 92, 33, 91, 25], ⟨789, true, (2821/20000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [60, 52, 7, 34, 95, 1, 42], ⟨469, true, (106753/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [68, 27, 17, 8, 106, 50, 101], ⟨16, true, (221353/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [69, 2, 95, 19, 107, 51, 102], ⟨17, true, (1001/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [70, 3, 96, 20, 48, 101], ⟨79, true, (94141/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [71, 4, 97, 21, 65, 74], ⟨247, false, (31377/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [69, 87, 89, 56, 71, 18], ⟨347, false, (516061/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (516061/1000000)⟩, ⟨247, false, (31377/50000)⟩, ⟨79, true, (94141/1000000)⟩, ⟨17, true, (1001/8000)⟩, ⟨16, true, (221353/1000000)⟩, ⟨469, true, (106753/500000)⟩, ⟨789, true, (2821/20000)⟩, ⟨479, true, (74129/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [69, 85, 7, 90, 30, 20, 29], ⟨37, true, (178989/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 86, 8, 91, 110, 5, 29], ⟨67, true, (1779/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 87, 9, 92, 91, 88, 34], ⟨678, true, (6651/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [18, 87, 88, 20, 55, 14, 94], ⟨457, true, (78349/500000)⟩⟩, ⟨.polynomial 48, [41, 6, 11], ⟨49, true, (29971/62500)⟩⟩, ⟨.polynomial 49, [112, 8, 93], ⟨15, true, (2489/8000)⟩⟩, ⟨.polynomial 50, [10, 111, 92], ⟨18, true, (407353/1000000)⟩⟩, ⟨.polynomial 51, [5, 9, 91], ⟨69, true, (365041/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (365041/1000000)⟩, ⟨18, true, (407353/1000000)⟩, ⟨15, true, (2489/8000)⟩, ⟨49, true, (29971/62500)⟩, ⟨457, true, (78349/500000)⟩, ⟨678, true, (6651/62500)⟩, ⟨67, true, (1779/10000)⟩, ⟨37, true, (178989/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨69, true, (365041/1000000)⟩, ⟨18, true, (407353/1000000)⟩, ⟨15, true, (2489/8000)⟩, ⟨49, true, (29971/62500)⟩, ⟨457, true, (78349/500000)⟩, ⟨678, true, (6651/62500)⟩, ⟨67, true, (1779/10000)⟩, ⟨37, true, (178989/500000)⟩, ⟨347, false, (516061/1000000)⟩, ⟨247, false, (31377/50000)⟩, ⟨17, true, (1001/8000)⟩, ⟨16, true, (221353/1000000)⟩, ⟨469, true, (106753/500000)⟩, ⟨789, true, (2821/20000)⟩, ⟨479, true, (74129/500000)⟩, ⟨47, false, (488073/1000000)⟩, ⟨467, true, (35411/250000)⟩, ⟨456, true, (9953/62500)⟩, ⟨469, false, (410197/1000000)⟩, ⟨268, true, (126447/1000000)⟩, ⟨368, true, (63481/500000)⟩, ⟨167, true, (107773/1000000)⟩, ⟨269, false, (113569/200000)⟩, ⟨134, false, (660411/1000000)⟩, ⟨13, true, (61681/200000)⟩, ⟨269, true, (185787/500000)⟩, ⟨259, true, (64919/200000)⟩, ⟨124, true, (508863/1000000)⟩, ⟨239, true, (434249/1000000)⟩, ⟨24, true, (351933/1000000)⟩, ⟨689, true, (83617/500000)⟩, ⟨178, true, (124713/1000000)⟩, ⟨146, true, (169383/1000000)⟩, ⟨129, true, (32557/250000)⟩, ⟨346, true, (6747/62500)⟩, ⟨267, true, (92787/500000)⟩, ⟨237, true, (248249/1000000)⟩, ⟨589, true, (114381/1000000)⟩, ⟨14, true, (282961/1000000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 30, 32, 34, 35, 39, 40, 41, 43, 46, 47, 48, 49, 54, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [75, 73, 17], ⟨245, true, (10789/31250)⟩⟩, ⟨.polynomial 69, [76, 36, 17], ⟨247, true, (210109/500000)⟩⟩, ⟨.polynomial 53, [36, 70, 18], ⟨347, true, (85649/250000)⟩⟩, ⟨.polynomial 70, [37, 70, 15], ⟨349, true, (207229/500000)⟩⟩, ⟨.polynomial 54, [72, 24, 9], ⟨378, true, (163189/500000)⟩⟩, ⟨.polynomial 55, [25, 72, 35], ⟨389, true, (96799/250000)⟩⟩, ⟨.polynomial 56, [10, 69, 67], ⟨145, true, (171349/500000)⟩⟩, ⟨.polynomial 1, [70, 21, 65], ⟨149, true, (167129/500000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (167129/500000)⟩, ⟨145, true, (171349/500000)⟩, ⟨389, true, (96799/250000)⟩, ⟨378, true, (163189/500000)⟩, ⟨349, true, (207229/500000)⟩, ⟨347, true, (85649/250000)⟩, ⟨247, true, (210109/500000)⟩, ⟨245, true, (10789/31250)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [29, 66, 65], ⟨169, true, (293773/1000000)⟩⟩, ⟨.polynomial 58, [40, 67, 22], ⟨189, true, (358763/1000000)⟩⟩, ⟨.polynomial 4, [39, 43, 94, 84, 60], ⟨29, true, (32277/250000)⟩⟩, ⟨.polynomial 71, [49, 76, 92, 4, 66], ⟨148, true, (176707/1000000)⟩⟩, ⟨.polynomial 59, [36, 5, 14, 82, 56], ⟨14, true, (28767/100000)⟩⟩, ⟨.polynomial 60, [95, 38, 13, 88, 31], ⟨26, true, (33401/200000)⟩⟩, ⟨.polynomial 61, [95, 51, 91, 79, 66], ⟨489, true, (55349/500000)⟩⟩, ⟨.polynomial 72, [4, 28, 92, 87, 61], ⟨79, true, (94599/1000000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (94599/1000000)⟩, ⟨489, true, (55349/500000)⟩, ⟨26, true, (33401/200000)⟩, ⟨14, true, (28767/100000)⟩, ⟨148, true, (176707/1000000)⟩, ⟨29, true, (32277/250000)⟩, ⟨189, true, (358763/1000000)⟩, ⟨169, true, (293773/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 82, [42, 1, 87, 80, 65], ⟨589, true, (114857/1000000)⟩⟩, ⟨.polynomial 73, [91, 74, 89, 29, 39], ⟨479, true, (37157/250000)⟩⟩, ⟨.polynomial 62, [94, 18, 12, 4, 46, 96, 64], ⟨36, true, (9931/62500)⟩⟩, ⟨.polynomial 63, [20, 44, 9, 5, 98, 38, 70], ⟨126, true, (127987/500000)⟩⟩, ⟨.polynomial 74, [49, 88, 95, 27, 102, 56, 28], ⟨26, true, (172671/1000000)⟩⟩, ⟨.polynomial 24, [87, 48, 93, 91, 49, 84, 63], ⟨237, true, (250741/1000000)⟩⟩, ⟨.polynomial 25, [79, 49, 94, 54, 47, 85, 64], ⟨267, true, (189731/1000000)⟩⟩, ⟨.polynomial 65, [99, 35, 17, 98, 51, 85, 69], ⟨346, true, (110029/1000000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (110029/1000000)⟩, ⟨267, true, (189731/1000000)⟩, ⟨237, true, (250741/1000000)⟩, ⟨26, true, (172671/1000000)⟩, ⟨126, true, (127987/500000)⟩, ⟨36, true, (9931/62500)⟩, ⟨479, true, (37157/250000)⟩, ⟨589, true, (114857/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [108, 6, 103, 22, 13, 87, 39], ⟨129, true, (132991/1000000)⟩⟩, ⟨.polynomial 26, [108, 88, 27, 22, 49, 29, 69], ⟨47, true, (243093/1000000)⟩⟩, ⟨.polynomial 76, [55, 86, 100, 106, 15, 30, 80], ⟨257, true, (140859/1000000)⟩⟩, ⟨.polynomial 27, [108, 18, 12, 38, 30, 86, 78], ⟨146, true, (43343/250000)⟩⟩, ⟨.polynomial 77, [57, 86, 102, 38, 17, 91, 82], ⟨127, true, (157727/1000000)⟩⟩, ⟨.polynomial 28, [110, 87, 14, 39, 106, 92, 83], ⟨178, true, (3127/25000)⟩⟩, ⟨.polynomial 78, [22, 50, 71, 92, 26, 89, 53], ⟨689, true, (4299/25000)⟩⟩, ⟨.polynomial 32, [10, 113, 106], ⟨24, true, (358671/1000000)⟩⟩]
def state30 : List Endpoint := [⟨24, true, (358671/1000000)⟩, ⟨689, true, (4299/25000)⟩, ⟨178, true, (3127/25000)⟩, ⟨127, true, (157727/1000000)⟩, ⟨146, true, (43343/250000)⟩, ⟨257, true, (140859/1000000)⟩, ⟨47, true, (243093/1000000)⟩, ⟨129, true, (132991/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨24, true, (358671/1000000)⟩, ⟨689, true, (4299/25000)⟩, ⟨178, true, (3127/25000)⟩, ⟨127, true, (157727/1000000)⟩, ⟨146, true, (43343/250000)⟩, ⟨257, true, (140859/1000000)⟩, ⟨47, true, (243093/1000000)⟩, ⟨129, true, (132991/1000000)⟩, ⟨346, true, (110029/1000000)⟩, ⟨267, true, (189731/1000000)⟩, ⟨237, true, (250741/1000000)⟩, ⟨26, true, (172671/1000000)⟩, ⟨126, true, (127987/500000)⟩, ⟨36, true, (9931/62500)⟩, ⟨589, true, (114857/1000000)⟩, ⟨79, true, (94599/1000000)⟩, ⟨489, true, (55349/500000)⟩, ⟨14, true, (28767/100000)⟩, ⟨148, true, (176707/1000000)⟩, ⟨29, true, (32277/250000)⟩, ⟨145, true, (171349/500000)⟩, ⟨378, true, (163189/500000)⟩, ⟨245, true, (10789/31250)⟩, ⟨18, true, (407353/1000000)⟩, ⟨15, true, (2489/8000)⟩, ⟨457, true, (78349/500000)⟩, ⟨678, true, (6651/62500)⟩, ⟨67, true, (1779/10000)⟩, ⟨37, true, (178989/500000)⟩, ⟨247, false, (31377/50000)⟩, ⟨17, true, (1001/8000)⟩, ⟨469, true, (106753/500000)⟩, ⟨467, true, (35411/250000)⟩, ⟨268, true, (126447/1000000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 25, 27, 31, 33, 34, 36, 37, 38, 39, 41, 42, 44, 48, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [13, 77, 8], ⟨34, true, (14477/40000)⟩⟩, ⟨.polynomial 79, [29, 16, 62], ⟨39, true, (545577/1000000)⟩⟩, ⟨.polynomial 35, [29, 17, 54], ⟨69, true, (365499/1000000)⟩⟩, ⟨.polynomial 36, [13, 70, 64], ⟨239, true, (436741/1000000)⟩⟩, ⟨.polynomial 80, [74, 16, 8], ⟨124, true, (261173/500000)⟩⟩, ⟨.polynomial 38, [75, 14, 37], ⟨247, true, (679/1600)⟩⟩, ⟨.polynomial 81, [11, 73, 61], ⟨259, true, (326859/1000000)⟩⟩, ⟨.polynomial 39, [16, 40, 33], ⟨278, true, (211297/500000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (211297/500000)⟩, ⟨259, true, (326859/1000000)⟩, ⟨247, true, (679/1600)⟩, ⟨124, true, (261173/500000)⟩, ⟨239, true, (436741/1000000)⟩, ⟨69, true, (365499/1000000)⟩, ⟨39, true, (545577/1000000)⟩, ⟨34, true, (14477/40000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [17, 75, 60], ⟨269, true, (375731/1000000)⟩⟩, ⟨.polynomial 45, [33], ⟨13, true, (2489/8000)⟩⟩, ⟨.polynomial 68, [30], ⟨134, false, (328651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 81, 88, 22, 30, 55], ⟨269, false, (567381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [63, 82, 89, 23, 42, 15, 70], ⟨167, true, (108847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 69, 43, 88, 89, 73, 31], ⟨478, true, (132833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 15, 11, 87, 94, 85, 10], ⟨236, true, (16211/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [60, 19, 27, 85, 57, 52], ⟨169, false, (456699/1000000)⟩⟩]
def state32 : List Endpoint := [⟨169, false, (456699/1000000)⟩, ⟨236, true, (16211/125000)⟩, ⟨478, true, (132833/1000000)⟩, ⟨167, true, (108847/1000000)⟩, ⟨269, false, (567381/1000000)⟩, ⟨134, false, (328651/500000)⟩, ⟨13, true, (2489/8000)⟩, ⟨269, true, (375731/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 48, 25, 86, 87, 80, 37], ⟨368, true, (63793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [61, 48, 8, 87, 52, 83], ⟨268, true, (31759/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [61, 72, 0, 30, 40, 38, 78], ⟨456, true, (32059/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 73, 1, 31, 13, 77, 5], ⟨467, true, (143019/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 72, 87, 29, 20, 97, 69], ⟨47, false, (243343/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 73, 88, 30, 90, 52], ⟨479, true, (119/800)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 74, 89, 31, 88, 23], ⟨789, true, (7097/50000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [57, 49, 5, 32, 92, 1, 39], ⟨469, true, (215623/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (215623/1000000)⟩, ⟨789, true, (7097/50000)⟩, ⟨479, true, (119/800)⟩, ⟨47, false, (243343/500000)⟩, ⟨467, true, (143019/1000000)⟩, ⟨456, true, (32059/200000)⟩, ⟨268, true, (31759/250000)⟩, ⟨368, true, (63793/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 25, 15, 6, 103, 47, 98], ⟨16, true, (11401/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [66, 2, 92, 17, 104, 48, 99], ⟨17, true, (126419/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [67, 3, 93, 18, 45, 98], ⟨79, true, (9473/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [68, 4, 94, 19, 62, 71], ⟨247, false, (12533/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 84, 86, 53, 68, 17], ⟨347, false, (64249/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [66, 82, 7, 87, 28, 19, 27], ⟨37, true, (362677/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 83, 8, 88, 107, 5, 27], ⟨67, true, (90639/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 84, 9, 89, 88, 85, 32], ⟨678, true, (10727/100000)⟩⟩]
def state34 : List Endpoint := [⟨678, true, (10727/100000)⟩, ⟨67, true, (90639/500000)⟩, ⟨37, true, (362677/1000000)⟩, ⟨347, false, (64249/125000)⟩, ⟨247, false, (12533/20000)⟩, ⟨79, true, (9473/100000)⟩, ⟨17, true, (126419/1000000)⟩, ⟨16, true, (11401/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 84, 85, 19, 52, 13, 91], ⟨457, true, (3151/20000)⟩⟩, ⟨.polynomial 0, [3, 6, 94], ⟨39, true, (550407/1000000)⟩⟩, ⟨.polynomial 48, [40, 7, 12], ⟨49, true, (486573/1000000)⟩⟩, ⟨.polynomial 49, [110, 9, 91], ⟨15, true, (312419/1000000)⟩⟩, ⟨.polynomial 50, [11, 109, 90], ⟨18, true, (20701/50000)⟩⟩, ⟨.polynomial 51, [6, 10, 89], ⟨69, true, (23063/62500)⟩⟩, ⟨.polynomial 52, [108, 106, 19], ⟨245, true, (69259/200000)⟩⟩, ⟨.polynomial 69, [109, 48, 19], ⟨247, true, (1703/4000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (1703/4000)⟩, ⟨245, true, (69259/200000)⟩, ⟨69, true, (23063/62500)⟩, ⟨18, true, (20701/50000)⟩, ⟨15, true, (312419/1000000)⟩, ⟨49, true, (486573/1000000)⟩, ⟨39, true, (550407/1000000)⟩, ⟨457, true, (3151/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 83, [84, 110, 16], ⟨269, false, (141537/250000)⟩⟩, ⟨.polynomial 53, [49, 104, 21], ⟨347, true, (5407/15625)⟩⟩, ⟨.polynomial 70, [50, 104, 18], ⟨349, true, (104663/250000)⟩⟩, ⟨.polynomial 54, [106, 26, 11], ⟨378, true, (20491/62500)⟩⟩, ⟨.polynomial 55, [27, 106, 45], ⟨389, true, (196273/500000)⟩⟩, ⟨.polynomial 56, [12, 103, 101], ⟨145, true, (6871/20000)⟩⟩, ⟨.polynomial 1, [104, 24, 99], ⟨149, true, (1339/4000)⟩⟩, ⟨.polynomial 57, [34, 100, 99], ⟨169, true, (294847/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (294847/1000000)⟩, ⟨149, true, (1339/4000)⟩, ⟨145, true, (6871/20000)⟩, ⟨389, true, (196273/500000)⟩, ⟨378, true, (20491/62500)⟩, ⟨349, true, (104663/250000)⟩, ⟨347, true, (5407/15625)⟩, ⟨269, false, (141537/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨169, true, (294847/1000000)⟩, ⟨149, true, (1339/4000)⟩, ⟨145, true, (6871/20000)⟩, ⟨389, true, (196273/500000)⟩, ⟨378, true, (20491/62500)⟩, ⟨349, true, (104663/250000)⟩, ⟨347, true, (5407/15625)⟩, ⟨269, false, (141537/250000)⟩, ⟨247, true, (1703/4000)⟩, ⟨245, true, (69259/200000)⟩, ⟨69, true, (23063/62500)⟩, ⟨18, true, (20701/50000)⟩, ⟨15, true, (312419/1000000)⟩, ⟨49, true, (486573/1000000)⟩, ⟨39, true, (550407/1000000)⟩, ⟨457, true, (3151/20000)⟩, ⟨678, true, (10727/100000)⟩, ⟨67, true, (90639/500000)⟩, ⟨37, true, (362677/1000000)⟩, ⟨347, false, (64249/125000)⟩, ⟨247, false, (12533/20000)⟩, ⟨17, true, (126419/1000000)⟩, ⟨16, true, (11401/50000)⟩, ⟨469, true, (215623/1000000)⟩, ⟨789, true, (7097/50000)⟩, ⟨47, false, (243343/500000)⟩, ⟨467, true, (143019/1000000)⟩, ⟨268, true, (31759/250000)⟩, ⟨368, true, (63793/500000)⟩, ⟨236, true, (16211/125000)⟩, ⟨478, true, (132833/1000000)⟩, ⟨134, false, (328651/500000)⟩, ⟨13, true, (2489/8000)⟩, ⟨269, true, (375731/1000000)⟩, ⟨259, true, (326859/1000000)⟩, ⟨124, true, (261173/500000)⟩, ⟨239, true, (436741/1000000)⟩, ⟨34, true, (14477/40000)⟩, ⟨24, true, (358671/1000000)⟩, ⟨689, true, (4299/25000)⟩, ⟨178, true, (3127/25000)⟩, ⟨146, true, (43343/250000)⟩, ⟨129, true, (132991/1000000)⟩, ⟨267, true, (189731/1000000)⟩, ⟨237, true, (250741/1000000)⟩, ⟨26, true, (172671/1000000)⟩, ⟨589, true, (114857/1000000)⟩, ⟨14, true, (28767/100000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨139, true, (350343/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 37, 38, 39, 41, 43, 44, 47, 48, 49, 50, 52, 55, 57, 58, 59, 62, 65, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [40, 67, 24], ⟨189, true, (18001/50000)⟩⟩, ⟨.polynomial 4, [39, 43, 94, 84, 60], ⟨29, true, (131293/1000000)⟩⟩, ⟨.polynomial 71, [49, 76, 92, 4, 66], ⟨148, true, (88843/500000)⟩⟩, ⟨.polynomial 59, [35, 5, 15, 82, 56], ⟨14, true, (1811/6250)⟩⟩, ⟨.polynomial 61, [94, 50, 90, 78, 65], ⟨489, true, (110851/1000000)⟩⟩, ⟨.polynomial 72, [3, 29, 91, 86, 60], ⟨79, true, (19017/200000)⟩⟩, ⟨.polynomial 82, [40, 1, 86, 79, 64], ⟨589, true, (115201/1000000)⟩⟩, ⟨.polynomial 73, [90, 73, 88, 30, 14], ⟨479, true, (149421/1000000)⟩⟩]
def state37 : List Endpoint := [⟨479, true, (149421/1000000)⟩, ⟨589, true, (115201/1000000)⟩, ⟨79, true, (19017/200000)⟩, ⟨489, true, (110851/1000000)⟩, ⟨14, true, (1811/6250)⟩, ⟨148, true, (88843/500000)⟩, ⟨29, true, (131293/1000000)⟩, ⟨189, true, (18001/50000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [89, 47, 88, 74, 15], ⟨789, true, (142249/1000000)⟩⟩, ⟨.polynomial 62, [94, 19, 12, 54, 45, 96, 64], ⟨36, true, (81573/500000)⟩⟩, ⟨.polynomial 63, [21, 43, 9, 55, 98, 37, 70], ⟨126, true, (131719/500000)⟩⟩, ⟨.polynomial 85, [41, 40, 15, 95, 89, 54, 30], ⟨268, true, (63583/500000)⟩⟩, ⟨.polynomial 74, [50, 89, 96, 30, 103, 56, 31], ⟨26, true, (87943/500000)⟩⟩, ⟨.polynomial 24, [88, 48, 94, 92, 49, 85, 64], ⟨237, true, (63407/250000)⟩⟩, ⟨.polynomial 25, [80, 49, 95, 55, 47, 86, 65], ⟨267, true, (4841/25000)⟩⟩, ⟨.polynomial 65, [100, 38, 18, 99, 51, 86, 70], ⟨346, true, (6943/62500)⟩⟩]
def state38 : List Endpoint := [⟨346, true, (6943/62500)⟩, ⟨267, true, (4841/25000)⟩, ⟨237, true, (63407/250000)⟩, ⟨26, true, (87943/500000)⟩, ⟨268, true, (63583/500000)⟩, ⟨126, true, (131719/500000)⟩, ⟨36, true, (81573/500000)⟩, ⟨789, true, (142249/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [109, 8, 104, 24, 14, 88, 41], ⟨129, true, (134997/1000000)⟩⟩, ⟨.polynomial 26, [109, 89, 29, 23, 49, 32, 70], ⟨47, true, (245703/1000000)⟩⟩, ⟨.polynomial 76, [56, 87, 101, 107, 16, 33, 81], ⟨257, true, (28431/200000)⟩⟩, ⟨.polynomial 27, [109, 19, 14, 41, 32, 87, 79], ⟨146, true, (87677/500000)⟩⟩, ⟨.polynomial 77, [58, 87, 103, 41, 18, 92, 83], ⟨127, true, (79899/500000)⟩⟩, ⟨.polynomial 86, [58, 88, 26, 42, 35, 93, 84], ⟨137, true, (82579/500000)⟩⟩, ⟨.polynomial 28, [112, 89, 17, 43, 108, 94, 85], ⟨178, true, (5011/40000)⟩⟩, ⟨.polynomial 78, [24, 51, 73, 94, 28, 91, 54], ⟨689, true, (8689/50000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (8689/50000)⟩, ⟨178, true, (5011/40000)⟩, ⟨137, true, (82579/500000)⟩, ⟨127, true, (79899/500000)⟩, ⟨146, true, (87677/500000)⟩, ⟨257, true, (28431/200000)⟩, ⟨47, true, (245703/1000000)⟩, ⟨129, true, (134997/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨689, true, (8689/50000)⟩, ⟨178, true, (5011/40000)⟩, ⟨137, true, (82579/500000)⟩, ⟨127, true, (79899/500000)⟩, ⟨146, true, (87677/500000)⟩, ⟨257, true, (28431/200000)⟩, ⟨47, true, (245703/1000000)⟩, ⟨129, true, (134997/1000000)⟩, ⟨346, true, (6943/62500)⟩, ⟨267, true, (4841/25000)⟩, ⟨237, true, (63407/250000)⟩, ⟨26, true, (87943/500000)⟩, ⟨268, true, (63583/500000)⟩, ⟨126, true, (131719/500000)⟩, ⟨36, true, (81573/500000)⟩, ⟨789, true, (142249/1000000)⟩, ⟨589, true, (115201/1000000)⟩, ⟨79, true, (19017/200000)⟩, ⟨489, true, (110851/1000000)⟩, ⟨14, true, (1811/6250)⟩, ⟨148, true, (88843/500000)⟩, ⟨29, true, (131293/1000000)⟩, ⟨145, true, (6871/20000)⟩, ⟨378, true, (20491/62500)⟩, ⟨245, true, (69259/200000)⟩, ⟨18, true, (20701/50000)⟩, ⟨15, true, (312419/1000000)⟩, ⟨457, true, (3151/20000)⟩, ⟨678, true, (10727/100000)⟩, ⟨67, true, (90639/500000)⟩, ⟨37, true, (362677/1000000)⟩, ⟨247, false, (12533/20000)⟩, ⟨17, true, (126419/1000000)⟩, ⟨467, true, (143019/1000000)⟩, ⟨478, true, (132833/1000000)⟩, ⟨269, true, (375731/1000000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 28, 33, 35, 36, 39, 40, 41, 42, 44, 45, 50, 54, 57, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 87, [71, 15, 35, 34, 70, 28, 36], ⟨469, true, (215763/1000000)⟩⟩, ⟨.polynomial 32, [12, 79, 72], ⟨24, true, (180943/500000)⟩⟩, ⟨.polynomial 66, [16, 80, 10], ⟨34, true, (183617/500000)⟩⟩, ⟨.polynomial 79, [33, 20, 65], ⟨39, true, (275381/500000)⟩⟩, ⟨.polynomial 35, [33, 21, 57], ⟨69, true, (369363/1000000)⟩⟩, ⟨.polynomial 36, [15, 73, 67], ⟨239, true, (109907/250000)⟩⟩, ⟨.polynomial 80, [77, 19, 10], ⟨124, true, (33237/62500)⟩⟩, ⟨.polynomial 38, [78, 16, 40], ⟨247, true, (429659/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (429659/1000000)⟩, ⟨124, true, (33237/62500)⟩, ⟨239, true, (109907/250000)⟩, ⟨69, true, (369363/1000000)⟩, ⟨39, true, (275381/500000)⟩, ⟨34, true, (183617/500000)⟩, ⟨24, true, (180943/500000)⟩, ⟨469, true, (215763/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 88, [79, 53, 7], ⟨269, false, (70751/125000)⟩⟩, ⟨.polynomial 81, [14, 77, 65], ⟨259, true, (65631/200000)⟩⟩, ⟨.polynomial 39, [19, 22, 38], ⟨278, true, (107019/250000)⟩⟩, ⟨.polynomial 40, [20, 79, 64], ⟨269, true, (9491/25000)⟩⟩, ⟨.polynomial 41, [14, 74, 66], ⟨139, true, (175579/500000)⟩⟩, ⟨.polynomial 45, [39], ⟨13, true, (312419/1000000)⟩⟩, ⟨.polynomial 68, [36], ⟨134, false, (13129/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 86, 93, 26, 47, 18, 74], ⟨167, true, (109397/1000000)⟩⟩]
def state41 : List Endpoint := [⟨167, true, (109397/1000000)⟩, ⟨134, false, (13129/20000)⟩, ⟨13, true, (312419/1000000)⟩, ⟨139, true, (175579/500000)⟩, ⟨269, true, (9491/25000)⟩, ⟨278, true, (107019/250000)⟩, ⟨259, true, (65631/200000)⟩, ⟨269, false, (70751/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 73, 48, 92, 93, 77, 36], ⟨478, true, (66489/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 17, 12, 91, 98, 89, 11], ⟨236, true, (129997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [64, 22, 31, 89, 61, 56], ⟨169, false, (456677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 52, 28, 90, 91, 84, 42], ⟨368, true, (63927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [65, 19, 8, 91, 57, 87], ⟨268, true, (12759/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [66, 20, 9, 92, 66], ⟨469, false, (402131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [66, 77, 1, 35, 46, 44, 83], ⟨456, true, (32143/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [67, 78, 2, 36, 15, 82, 6], ⟨467, true, (144027/1000000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (144027/1000000)⟩, ⟨456, true, (32143/200000)⟩, ⟨469, false, (402131/1000000)⟩, ⟨268, true, (12759/100000)⟩, ⟨368, true, (63927/500000)⟩, ⟨169, false, (456677/1000000)⟩, ⟨236, true, (129997/1000000)⟩, ⟨478, true, (66489/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [15, 77, 92, 33, 22, 102, 74], ⟨47, false, (97063/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 78, 93, 34, 95, 24], ⟨479, true, (149481/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [17, 79, 94, 35, 93, 26], ⟨789, true, (142583/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [63, 55, 6, 36, 97, 1, 45], ⟨469, true, (5417/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [70, 28, 16, 7, 108, 53, 103], ⟨16, true, (116159/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [71, 2, 97, 18, 109, 54, 104], ⟨17, true, (15891/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [72, 3, 98, 19, 51, 103], ⟨79, true, (95181/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [73, 4, 99, 20, 68, 76], ⟨247, false, (626007/1000000)⟩⟩]
def state43 : List Endpoint := [⟨247, false, (626007/1000000)⟩, ⟨79, true, (95181/1000000)⟩, ⟨17, true, (15891/125000)⟩, ⟨16, true, (116159/500000)⟩, ⟨469, true, (5417/25000)⟩, ⟨789, true, (142583/1000000)⟩, ⟨479, true, (149481/1000000)⟩, ⟨47, false, (97063/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 89, 91, 59, 73, 17], ⟨347, false, (256713/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [71, 87, 7, 92, 30, 19, 29], ⟨37, true, (1827/5000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [72, 88, 8, 93, 112, 5, 29], ⟨67, true, (22927/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [73, 89, 9, 94, 93, 90, 35], ⟨678, true, (107599/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [17, 89, 90, 20, 58, 13, 96], ⟨457, true, (157813/1000000)⟩⟩, ⟨.polynomial 0, [3, 6, 99], ⟨39, true, (553581/1000000)⟩⟩, ⟨.polynomial 48, [44, 7, 12], ⟨49, true, (98073/200000)⟩⟩, ⟨.polynomial 49, [115, 9, 96], ⟨15, true, (39141/125000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (39141/125000)⟩, ⟨49, true, (98073/200000)⟩, ⟨39, true, (553581/1000000)⟩, ⟨457, true, (157813/1000000)⟩, ⟨678, true, (107599/1000000)⟩, ⟨67, true, (22927/125000)⟩, ⟨37, true, (1827/5000)⟩, ⟨347, false, (256713/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨15, true, (39141/125000)⟩, ⟨49, true, (98073/200000)⟩, ⟨39, true, (553581/1000000)⟩, ⟨457, true, (157813/1000000)⟩, ⟨678, true, (107599/1000000)⟩, ⟨67, true, (22927/125000)⟩, ⟨37, true, (1827/5000)⟩, ⟨347, false, (256713/500000)⟩, ⟨247, false, (626007/1000000)⟩, ⟨79, true, (95181/1000000)⟩, ⟨17, true, (15891/125000)⟩, ⟨16, true, (116159/500000)⟩, ⟨469, true, (5417/25000)⟩, ⟨789, true, (142583/1000000)⟩, ⟨479, true, (149481/1000000)⟩, ⟨47, false, (97063/200000)⟩, ⟨467, true, (144027/1000000)⟩, ⟨456, true, (32143/200000)⟩, ⟨469, false, (402131/1000000)⟩, ⟨368, true, (63927/500000)⟩, ⟨236, true, (129997/1000000)⟩, ⟨478, true, (66489/500000)⟩, ⟨167, true, (109397/1000000)⟩, ⟨134, false, (13129/20000)⟩, ⟨13, true, (312419/1000000)⟩, ⟨139, true, (175579/500000)⟩, ⟨269, true, (9491/25000)⟩, ⟨259, true, (65631/200000)⟩, ⟨124, true, (33237/62500)⟩, ⟨239, true, (109907/250000)⟩, ⟨34, true, (183617/500000)⟩, ⟨24, true, (180943/500000)⟩, ⟨689, true, (8689/50000)⟩, ⟨178, true, (5011/40000)⟩, ⟨146, true, (87677/500000)⟩, ⟨129, true, (134997/1000000)⟩, ⟨346, true, (6943/62500)⟩, ⟨267, true, (4841/25000)⟩, ⟨237, true, (63407/250000)⟩, ⟨26, true, (87943/500000)⟩, ⟨589, true, (115201/1000000)⟩, ⟨14, true, (1811/6250)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 37, 38, 40, 41, 44, 47, 48, 49, 50, 51, 56, 59, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [11, 80, 61], ⟨18, true, (209159/500000)⟩⟩, ⟨.polynomial 51, [6, 10, 60], ⟨69, true, (371597/1000000)⟩⟩, ⟨.polynomial 52, [79, 77, 19], ⟨245, true, (69343/200000)⟩⟩, ⟨.polynomial 69, [80, 40, 19], ⟨247, true, (430667/1000000)⟩⟩, ⟨.polynomial 83, [55, 81, 16], ⟨269, false, (565091/1000000)⟩⟩, ⟨.polynomial 53, [41, 75, 21], ⟨347, true, (69623/200000)⟩⟩, ⟨.polynomial 70, [42, 75, 18], ⟨349, true, (13149/31250)⟩⟩, ⟨.polynomial 54, [77, 26, 11], ⟨378, true, (328453/1000000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (328453/1000000)⟩, ⟨349, true, (13149/31250)⟩, ⟨347, true, (69623/200000)⟩, ⟨269, false, (565091/1000000)⟩, ⟨247, true, (430667/1000000)⟩, ⟨245, true, (69343/200000)⟩, ⟨69, true, (371597/1000000)⟩, ⟨18, true, (209159/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [27, 77, 40], ⟨389, true, (197317/500000)⟩⟩, ⟨.polynomial 56, [12, 74, 72], ⟨145, true, (343813/1000000)⟩⟩, ⟨.polynomial 1, [75, 24, 70], ⟨149, true, (335481/1000000)⟩⟩, ⟨.polynomial 57, [33, 71, 70], ⟨169, true, (295397/1000000)⟩⟩, ⟨.polynomial 58, [45, 72, 25], ⟨189, true, (180429/500000)⟩⟩, ⟨.polynomial 4, [44, 48, 99, 89, 65], ⟨29, true, (132643/1000000)⟩⟩, ⟨.polynomial 71, [55, 81, 97, 4, 71], ⟨148, true, (89037/500000)⟩⟩, ⟨.polynomial 59, [39, 5, 15, 87, 61], ⟨14, true, (4543/15625)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (4543/15625)⟩, ⟨148, true, (89037/500000)⟩, ⟨29, true, (132643/1000000)⟩, ⟨189, true, (180429/500000)⟩, ⟨169, true, (295397/1000000)⟩, ⟨149, true, (335481/1000000)⟩, ⟨145, true, (343813/1000000)⟩, ⟨389, true, (197317/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 89, [93, 48, 42, 80, 34], ⟨268, true, (31997/250000)⟩⟩, ⟨.polynomial 61, [100, 57, 96, 84, 71], ⟨489, true, (110961/1000000)⟩⟩, ⟨.polynomial 72, [4, 31, 97, 92, 66], ⟨79, true, (95401/1000000)⟩⟩, ⟨.polynomial 82, [46, 1, 92, 85, 70], ⟨589, true, (57703/500000)⟩⟩, ⟨.polynomial 73, [96, 79, 94, 32, 15], ⟨479, true, (1199/8000)⟩⟩, ⟨.polynomial 84, [95, 53, 94, 80, 16], ⟨789, true, (28563/200000)⟩⟩, ⟨.polynomial 62, [100, 20, 13, 61, 51, 102, 70], ⟨36, true, (165591/1000000)⟩⟩, ⟨.polynomial 63, [22, 49, 10, 62, 104, 6, 76], ⟨126, true, (268767/1000000)⟩⟩]
def state47 : List Endpoint := [⟨126, true, (268767/1000000)⟩, ⟨36, true, (165591/1000000)⟩, ⟨789, true, (28563/200000)⟩, ⟨479, true, (1199/8000)⟩, ⟨589, true, (57703/500000)⟩, ⟨79, true, (95401/1000000)⟩, ⟨489, true, (110961/1000000)⟩, ⟨268, true, (31997/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 85, [45, 44, 16, 101, 95, 61, 31], ⟨268, true, (128239/1000000)⟩⟩, ⟨.polynomial 74, [56, 95, 102, 31, 109, 63, 32], ⟨26, true, (88839/500000)⟩⟩, ⟨.polynomial 24, [94, 54, 100, 98, 55, 91, 70], ⟨237, true, (255857/1000000)⟩⟩, ⟨.polynomial 25, [86, 55, 101, 61, 53, 92, 71], ⟨267, true, (49103/250000)⟩⟩, ⟨.polynomial 65, [106, 40, 19, 105, 57, 92, 76], ⟨346, true, (111729/1000000)⟩⟩, ⟨.polynomial 75, [115, 8, 110, 25, 15, 94, 44], ⟨129, true, (68333/500000)⟩⟩, ⟨.polynomial 26, [115, 95, 30, 24, 54, 33, 76], ⟨47, true, (247093/1000000)⟩⟩, ⟨.polynomial 76, [62, 93, 107, 113, 17, 34, 87], ⟨257, true, (14281/100000)⟩⟩]
def state48 : List Endpoint := [⟨257, true, (14281/100000)⟩, ⟨47, true, (247093/1000000)⟩, ⟨129, true, (68333/500000)⟩, ⟨346, true, (111729/1000000)⟩, ⟨267, true, (49103/250000)⟩, ⟨237, true, (255857/1000000)⟩, ⟨26, true, (88839/500000)⟩, ⟨268, true, (128239/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨257, true, (14281/100000)⟩, ⟨47, true, (247093/1000000)⟩, ⟨129, true, (68333/500000)⟩, ⟨346, true, (111729/1000000)⟩, ⟨267, true, (49103/250000)⟩, ⟨237, true, (255857/1000000)⟩, ⟨26, true, (88839/500000)⟩, ⟨268, true, (128239/1000000)⟩, ⟨126, true, (268767/1000000)⟩, ⟨36, true, (165591/1000000)⟩, ⟨789, true, (28563/200000)⟩, ⟨589, true, (57703/500000)⟩, ⟨79, true, (95401/1000000)⟩, ⟨489, true, (110961/1000000)⟩, ⟨14, true, (4543/15625)⟩, ⟨148, true, (89037/500000)⟩, ⟨29, true, (132643/1000000)⟩, ⟨169, true, (295397/1000000)⟩, ⟨149, true, (335481/1000000)⟩, ⟨145, true, (343813/1000000)⟩, ⟨378, true, (328453/1000000)⟩, ⟨349, true, (13149/31250)⟩, ⟨245, true, (69343/200000)⟩, ⟨18, true, (209159/500000)⟩, ⟨15, true, (39141/125000)⟩, ⟨49, true, (98073/200000)⟩, ⟨39, true, (553581/1000000)⟩, ⟨457, true, (157813/1000000)⟩, ⟨678, true, (107599/1000000)⟩, ⟨67, true, (22927/125000)⟩, ⟨37, true, (1827/5000)⟩, ⟨247, false, (626007/1000000)⟩, ⟨17, true, (15891/125000)⟩, ⟨16, true, (116159/500000)⟩, ⟨467, true, (144027/1000000)⟩, ⟨368, true, (63927/500000)⟩, ⟨478, true, (66489/500000)⟩, ⟨134, false, (13129/20000)⟩, ⟨139, true, (175579/500000)⟩, ⟨269, true, (9491/25000)⟩, ⟨34, true, (183617/500000)⟩, ⟨24, true, (180943/500000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 48, 51, 53, 55, 57, 58, 62, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 27, [83, 17, 13, 33, 25, 61, 53], ⟨146, true, (176511/1000000)⟩⟩, ⟨.polynomial 77, [42, 61, 77, 33, 17, 66, 57], ⟨127, true, (160897/1000000)⟩⟩, ⟨.polynomial 86, [42, 62, 23, 34, 28, 67, 58], ⟨137, true, (83391/500000)⟩⟩, ⟨.polynomial 28, [86, 63, 16, 35, 82, 68, 59], ⟨178, true, (62693/500000)⟩⟩, ⟨.polynomial 78, [22, 39, 42, 68, 25, 65, 41], ⟨689, true, (174699/1000000)⟩⟩, ⟨.polynomial 87, [82, 15, 44, 41, 81, 33, 47], ⟨469, true, (43421/200000)⟩⟩, ⟨.polynomial 32, [12, 90, 83], ⟨24, true, (181839/500000)⟩⟩, ⟨.polynomial 66, [16, 91, 10], ⟨34, true, (4629/12500)⟩⟩]
def state49 : List Endpoint := [⟨34, true, (4629/12500)⟩, ⟨24, true, (181839/500000)⟩, ⟨469, true, (43421/200000)⟩, ⟨689, true, (174699/1000000)⟩, ⟨178, true, (62693/500000)⟩, ⟨137, true, (83391/500000)⟩, ⟨127, true, (160897/1000000)⟩, ⟨146, true, (176511/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [38, 20, 76], ⟨39, true, (553801/1000000)⟩⟩, ⟨.polynomial 35, [38, 21, 68], ⟨69, true, (371817/1000000)⟩⟩, ⟨.polynomial 36, [15, 84, 78], ⟨239, true, (441857/1000000)⟩⟩, ⟨.polynomial 80, [88, 19, 10], ⟨124, true, (269139/500000)⟩⟩, ⟨.polynomial 38, [89, 16, 46], ⟨247, true, (433439/1000000)⟩⟩, ⟨.polynomial 88, [90, 64, 7], ⟨269, false, (282333/500000)⟩⟩, ⟨.polynomial 81, [14, 88, 76], ⟨259, true, (32881/100000)⟩⟩, ⟨.polynomial 39, [19, 22, 43], ⟨278, true, (1729/4000)⟩⟩]
def state50 : List Endpoint := [⟨278, true, (1729/4000)⟩, ⟨259, true, (32881/100000)⟩, ⟨269, false, (282333/500000)⟩, ⟨247, true, (433439/1000000)⟩, ⟨124, true, (269139/500000)⟩, ⟨239, true, (441857/1000000)⟩, ⟨69, true, (371817/1000000)⟩, ⟨39, true, (553801/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [20, 90, 75], ⟨269, true, (95603/250000)⟩⟩, ⟨.polynomial 41, [14, 85, 77], ⟨139, true, (176391/500000)⟩⟩, ⟨.polynomial 45, [42], ⟨13, true, (39141/125000)⟩⟩, ⟨.polynomial 68, [38], ⟨134, false, (656187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [78, 97, 104, 26, 52, 18, 85], ⟨167, true, (109693/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 84, 53, 103, 104, 88, 36], ⟨478, true, (26607/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [74, 21, 30, 99, 71, 66], ⟨169, false, (91333/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 57, 27, 100, 101, 94, 43], ⟨368, true, (127979/1000000)⟩⟩]
def state51 : List Endpoint := [⟨368, true, (127979/1000000)⟩, ⟨169, false, (91333/200000)⟩, ⟨478, true, (26607/200000)⟩, ⟨167, true, (109693/1000000)⟩, ⟨134, false, (656187/1000000)⟩, ⟨13, true, (39141/125000)⟩, ⟨139, true, (176391/500000)⟩, ⟨269, true, (95603/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [75, 18, 7, 101, 75], ⟨469, false, (399359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [75, 86, 32, 33, 47, 44, 92], ⟨456, true, (80501/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [76, 87, 33, 34, 13, 91, 4], ⟨467, true, (72367/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [13, 86, 101, 31, 20, 111, 83], ⟨47, false, (48419/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [14, 87, 102, 32, 104, 22], ⟨479, true, (75029/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 88, 103, 33, 102, 24], ⟨789, true, (143073/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [72, 58, 37, 34, 106, 1, 43], ⟨469, true, (43441/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [79, 26, 14, 38, 117, 54, 112], ⟨16, true, (117607/500000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (117607/500000)⟩, ⟨469, true, (43441/200000)⟩, ⟨789, true, (143073/1000000)⟩, ⟨479, true, (75029/500000)⟩, ⟨47, false, (48419/100000)⟩, ⟨467, true, (72367/500000)⟩, ⟨456, true, (80501/500000)⟩, ⟨469, false, (399359/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨16, true, (117607/500000)⟩, ⟨469, true, (43441/200000)⟩, ⟨789, true, (143073/1000000)⟩, ⟨479, true, (75029/500000)⟩, ⟨47, false, (48419/100000)⟩, ⟨467, true, (72367/500000)⟩, ⟨456, true, (80501/500000)⟩, ⟨469, false, (399359/1000000)⟩, ⟨368, true, (127979/1000000)⟩, ⟨169, false, (91333/200000)⟩, ⟨478, true, (26607/200000)⟩, ⟨167, true, (109693/1000000)⟩, ⟨134, false, (656187/1000000)⟩, ⟨13, true, (39141/125000)⟩, ⟨139, true, (176391/500000)⟩, ⟨269, true, (95603/250000)⟩, ⟨278, true, (1729/4000)⟩, ⟨259, true, (32881/100000)⟩, ⟨124, true, (269139/500000)⟩, ⟨239, true, (441857/1000000)⟩, ⟨69, true, (371817/1000000)⟩, ⟨39, true, (553801/1000000)⟩, ⟨34, true, (4629/12500)⟩, ⟨24, true, (181839/500000)⟩, ⟨689, true, (174699/1000000)⟩, ⟨178, true, (62693/500000)⟩, ⟨146, true, (176511/1000000)⟩, ⟨47, true, (247093/1000000)⟩, ⟨129, true, (68333/500000)⟩, ⟨346, true, (111729/1000000)⟩, ⟨267, true, (49103/250000)⟩, ⟨237, true, (255857/1000000)⟩, ⟨26, true, (88839/500000)⟩, ⟨589, true, (57703/500000)⟩, ⟨14, true, (4543/15625)⟩, ⟨29, true, (132643/1000000)⟩, ⟨145, true, (343813/1000000)⟩, ⟨18, true, (209159/500000)⟩, ⟨457, true, (157813/1000000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 31, 33, 34, 35, 36, 37, 38, 43, 46, 48, 51, 55, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [45, 2, 70, 16, 82, 37, 77], ⟨17, true, (25517/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [46, 3, 71, 17, 36, 76], ⟨79, true, (3819/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [47, 4, 72, 18, 42, 50], ⟨247, false, (625517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 62, 64, 41, 47, 15], ⟨347, false, (513251/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 61, 7, 65, 26, 17, 25], ⟨37, true, (4587/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 62, 8, 66, 85, 5, 25], ⟨67, true, (9243/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 63, 9, 67, 66, 64, 30], ⟨678, true, (21553/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 63, 64, 18, 43, 13, 69], ⟨457, true, (78963/500000)⟩⟩]
def state53 : List Endpoint := [⟨457, true, (78963/500000)⟩, ⟨678, true, (21553/200000)⟩, ⟨67, true, (9243/50000)⟩, ⟨37, true, (4587/12500)⟩, ⟨347, false, (513251/1000000)⟩, ⟨247, false, (625517/1000000)⟩, ⟨79, true, (3819/40000)⟩, ⟨17, true, (25517/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [3, 6, 72], ⟨39, true, (111087/200000)⟩⟩, ⟨.polynomial 48, [36, 7, 12], ⟨49, true, (246313/500000)⟩⟩, ⟨.polynomial 49, [88, 9, 69], ⟨15, true, (62717/200000)⟩⟩, ⟨.polynomial 50, [11, 87, 69], ⟨18, true, (210607/500000)⟩⟩, ⟨.polynomial 51, [6, 10, 68], ⟨69, true, (74667/200000)⟩⟩, ⟨.polynomial 52, [86, 84, 19], ⟨245, true, (173501/500000)⟩⟩, ⟨.polynomial 69, [87, 44, 19], ⟨247, true, (217073/500000)⟩⟩, ⟨.polynomial 83, [63, 88, 16], ⟨269, false, (282283/500000)⟩⟩]
def state54 : List Endpoint := [⟨269, false, (282283/500000)⟩, ⟨247, true, (217073/500000)⟩, ⟨245, true, (173501/500000)⟩, ⟨69, true, (74667/200000)⟩, ⟨18, true, (210607/500000)⟩, ⟨15, true, (62717/200000)⟩, ⟨49, true, (246313/500000)⟩, ⟨39, true, (111087/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [45, 82, 21], ⟨347, true, (349463/1000000)⟩⟩, ⟨.polynomial 70, [46, 82, 18], ⟨349, true, (210967/500000)⟩⟩, ⟨.polynomial 54, [84, 26, 11], ⟨378, true, (41093/125000)⟩⟩, ⟨.polynomial 55, [27, 84, 43], ⟨389, true, (197839/500000)⟩⟩, ⟨.polynomial 56, [12, 81, 79], ⟨145, true, (171963/500000)⟩⟩, ⟨.polynomial 1, [82, 24, 78], ⟨149, true, (168029/500000)⟩⟩, ⟨.polynomial 57, [33, 79, 78], ⟨169, true, (295693/1000000)⟩⟩, ⟨.polynomial 58, [48, 80, 25], ⟨189, true, (361459/1000000)⟩⟩]
def state55 : List Endpoint := [⟨189, true, (361459/1000000)⟩, ⟨169, true, (295693/1000000)⟩, ⟨149, true, (168029/500000)⟩, ⟨145, true, (171963/500000)⟩, ⟨389, true, (197839/500000)⟩, ⟨378, true, (41093/125000)⟩, ⟨349, true, (210967/500000)⟩, ⟨347, true, (349463/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 4, [47, 52, 106, 96, 73], ⟨29, true, (33409/250000)⟩⟩, ⟨.polynomial 71, [59, 88, 104, 4, 79], ⟨148, true, (89127/500000)⟩⟩, ⟨.polynomial 59, [39, 5, 15, 94, 69], ⟨14, true, (291321/1000000)⟩⟩, ⟨.polynomial 89, [100, 51, 42, 87, 34], ⟨268, true, (16217/125000)⟩⟩, ⟨.polynomial 61, [107, 61, 103, 91, 79], ⟨489, true, (111027/1000000)⟩⟩, ⟨.polynomial 72, [4, 31, 104, 99, 74], ⟨79, true, (47819/500000)⟩⟩, ⟨.polynomial 82, [47, 1, 99, 92, 78], ⟨589, true, (57757/500000)⟩⟩, ⟨.polynomial 73, [103, 87, 101, 32, 15], ⟨479, true, (150101/1000000)⟩⟩]
def state56 : List Endpoint := [⟨479, true, (150101/1000000)⟩, ⟨589, true, (57757/500000)⟩, ⟨79, true, (47819/500000)⟩, ⟨489, true, (111027/1000000)⟩, ⟨268, true, (16217/125000)⟩, ⟨14, true, (291321/1000000)⟩, ⟨148, true, (89127/500000)⟩, ⟨29, true, (33409/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 84, [102, 56, 101, 88, 16], ⟨789, true, (143099/1000000)⟩⟩, ⟨.polynomial 62, [107, 20, 13, 65, 52, 109, 78], ⟨36, true, (167033/1000000)⟩⟩, ⟨.polynomial 63, [22, 49, 10, 66, 111, 6, 84], ⟨126, true, (13621/50000)⟩⟩, ⟨.polynomial 74, [58, 101, 108, 30, 115, 66, 31], ⟨26, true, (143/800)⟩⟩, ⟨.polynomial 24, [100, 54, 106, 104, 55, 97, 77], ⟨237, true, (32179/125000)⟩⟩, ⟨.polynomial 25, [93, 55, 107, 63, 52, 98, 78], ⟨267, true, (99147/500000)⟩⟩, ⟨.polynomial 65, [112, 39, 18, 111, 57, 98, 83], ⟨346, true, (112133/1000000)⟩⟩, ⟨.polynomial 75, [121, 7, 116, 24, 14, 100, 43], ⟨129, true, (68943/500000)⟩⟩]
def state57 : List Endpoint := [⟨129, true, (68943/500000)⟩, ⟨346, true, (112133/1000000)⟩, ⟨267, true, (99147/500000)⟩, ⟨237, true, (32179/125000)⟩, ⟨26, true, (143/800)⟩, ⟨126, true, (13621/50000)⟩, ⟨36, true, (167033/1000000)⟩, ⟨789, true, (143099/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨129, true, (68943/500000)⟩, ⟨346, true, (112133/1000000)⟩, ⟨267, true, (99147/500000)⟩, ⟨237, true, (32179/125000)⟩, ⟨26, true, (143/800)⟩, ⟨126, true, (13621/50000)⟩, ⟨36, true, (167033/1000000)⟩, ⟨789, true, (143099/1000000)⟩, ⟨589, true, (57757/500000)⟩, ⟨79, true, (47819/500000)⟩, ⟨489, true, (111027/1000000)⟩, ⟨268, true, (16217/125000)⟩, ⟨14, true, (291321/1000000)⟩, ⟨148, true, (89127/500000)⟩, ⟨29, true, (33409/250000)⟩, ⟨169, true, (295693/1000000)⟩, ⟨149, true, (168029/500000)⟩, ⟨145, true, (171963/500000)⟩, ⟨378, true, (41093/125000)⟩, ⟨349, true, (210967/500000)⟩, ⟨347, true, (349463/1000000)⟩, ⟨245, true, (173501/500000)⟩, ⟨18, true, (210607/500000)⟩, ⟨15, true, (62717/200000)⟩, ⟨49, true, (246313/500000)⟩, ⟨39, true, (111087/200000)⟩, ⟨457, true, (78963/500000)⟩, ⟨678, true, (21553/200000)⟩, ⟨67, true, (9243/50000)⟩, ⟨37, true, (4587/12500)⟩, ⟨247, false, (625517/1000000)⟩, ⟨17, true, (25517/200000)⟩, ⟨16, true, (117607/500000)⟩, ⟨467, true, (72367/500000)⟩, ⟨368, true, (127979/1000000)⟩, ⟨478, true, (26607/200000)⟩, ⟨134, false, (656187/1000000)⟩, ⟨13, true, (39141/125000)⟩, ⟨139, true, (176391/500000)⟩, ⟨269, true, (95603/250000)⟩, ⟨34, true, (4629/12500)⟩, ⟨24, true, (181839/500000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 45, 48, 50, 52, 53, 54, 55, 62, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 26, [84, 64, 23, 20, 37, 26, 46], ⟨47, true, (247953/1000000)⟩⟩, ⟨.polynomial 27, [83, 16, 11, 33, 25, 62, 54], ⟨146, true, (177233/1000000)⟩⟩, ⟨.polynomial 77, [43, 62, 77, 33, 16, 66, 58], ⟨127, true, (40397/250000)⟩⟩, ⟨.polynomial 86, [43, 63, 22, 34, 28, 67, 59], ⟨137, true, (83871/500000)⟩⟩, ⟨.polynomial 28, [86, 64, 14, 35, 82, 68, 60], ⟨178, true, (125457/1000000)⟩⟩, ⟨.polynomial 78, [21, 39, 43, 68, 24, 66, 41], ⟨689, true, (175341/1000000)⟩⟩, ⟨.polynomial 87, [82, 13, 45, 41, 81, 33, 48], ⟨469, true, (217939/1000000)⟩⟩, ⟨.polynomial 32, [11, 90, 83], ⟨24, true, (1459/4000)⟩⟩]
def state58 : List Endpoint := [⟨24, true, (1459/4000)⟩, ⟨469, true, (217939/1000000)⟩, ⟨689, true, (175341/1000000)⟩, ⟨178, true, (125457/1000000)⟩, ⟨137, true, (83871/500000)⟩, ⟨127, true, (40397/250000)⟩, ⟨146, true, (177233/1000000)⟩, ⟨47, true, (247953/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 66, [14, 91, 9], ⟨34, true, (186083/500000)⟩⟩, ⟨.polynomial 79, [38, 18, 76], ⟨39, true, (277799/500000)⟩⟩, ⟨.polynomial 35, [38, 19, 69], ⟨69, true, (186749/500000)⟩⟩, ⟨.polynomial 36, [14, 84, 78], ⟨239, true, (55429/125000)⟩⟩, ⟨.polynomial 80, [88, 17, 10], ⟨124, true, (542653/1000000)⟩⟩, ⟨.polynomial 38, [89, 15, 46], ⟨247, true, (109007/250000)⟩⟩, ⟨.polynomial 88, [90, 65, 7], ⟨269, false, (70479/125000)⟩⟩, ⟨.polynomial 39, [17, 26, 42], ⟨278, true, (87159/200000)⟩⟩]
def state59 : List Endpoint := [⟨278, true, (87159/200000)⟩, ⟨269, false, (70479/125000)⟩, ⟨247, true, (109007/250000)⟩, ⟨124, true, (542653/1000000)⟩, ⟨239, true, (55429/125000)⟩, ⟨69, true, (186749/500000)⟩, ⟨39, true, (277799/500000)⟩, ⟨34, true, (186083/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 40, [18, 89, 75], ⟨269, true, (192147/500000)⟩⟩, ⟨.polynomial 90, [18, 85, 10], ⟨349, true, (13221/31250)⟩⟩, ⟨.polynomial 41, [14, 85, 78], ⟨139, true, (176871/500000)⟩⟩, ⟨.polynomial 45, [42], ⟨13, true, (62717/200000)⟩⟩, ⟨.polynomial 68, [37], ⟨134, false, (328037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [79, 97, 104, 25, 52, 18, 85], ⟨167, true, (109881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 84, 53, 103, 104, 88, 35], ⟨478, true, (133061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 21, 28, 99, 72, 67], ⟨169, false, (456657/1000000)⟩⟩]
def state60 : List Endpoint := [⟨169, false, (456657/1000000)⟩, ⟨478, true, (133061/1000000)⟩, ⟨167, true, (109881/1000000)⟩, ⟨134, false, (328037/500000)⟩, ⟨13, true, (62717/200000)⟩, ⟨139, true, (176871/500000)⟩, ⟨349, true, (13221/31250)⟩, ⟨269, true, (192147/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 57, 26, 100, 101, 94, 42], ⟨368, true, (128049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [76, 18, 8, 101, 76], ⟨469, false, (397477/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [76, 87, 37, 31, 47, 43, 92], ⟨456, true, (16151/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [77, 88, 38, 32, 13, 91, 4], ⟨467, true, (29043/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [13, 87, 101, 30, 20, 111, 84], ⟨47, false, (60437/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [14, 88, 102, 31, 104, 22], ⟨479, true, (150417/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 89, 103, 32, 102, 24], ⟨789, true, (143391/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [79, 25, 14, 42, 116, 53, 111], ⟨16, true, (237187/1000000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (237187/1000000)⟩, ⟨789, true, (143391/1000000)⟩, ⟨479, true, (150417/1000000)⟩, ⟨47, false, (60437/125000)⟩, ⟨467, true, (29043/200000)⟩, ⟨456, true, (16151/100000)⟩, ⟨469, false, (397477/1000000)⟩, ⟨368, true, (128049/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨16, true, (237187/1000000)⟩, ⟨789, true, (143391/1000000)⟩, ⟨479, true, (150417/1000000)⟩, ⟨47, false, (60437/125000)⟩, ⟨467, true, (29043/200000)⟩, ⟨456, true, (16151/100000)⟩, ⟨469, false, (397477/1000000)⟩, ⟨368, true, (128049/1000000)⟩, ⟨169, false, (456657/1000000)⟩, ⟨478, true, (133061/1000000)⟩, ⟨167, true, (109881/1000000)⟩, ⟨134, false, (328037/500000)⟩, ⟨13, true, (62717/200000)⟩, ⟨139, true, (176871/500000)⟩, ⟨349, true, (13221/31250)⟩, ⟨269, true, (192147/500000)⟩, ⟨278, true, (87159/200000)⟩, ⟨269, false, (70479/125000)⟩, ⟨124, true, (542653/1000000)⟩, ⟨239, true, (55429/125000)⟩, ⟨69, true, (186749/500000)⟩, ⟨39, true, (277799/500000)⟩, ⟨34, true, (186083/500000)⟩, ⟨24, true, (1459/4000)⟩, ⟨469, true, (217939/1000000)⟩, ⟨689, true, (175341/1000000)⟩, ⟨178, true, (125457/1000000)⟩, ⟨146, true, (177233/1000000)⟩, ⟨47, true, (247953/1000000)⟩, ⟨129, true, (68943/500000)⟩, ⟨346, true, (112133/1000000)⟩, ⟨267, true, (99147/500000)⟩, ⟨237, true, (32179/125000)⟩, ⟨26, true, (143/800)⟩, ⟨589, true, (57757/500000)⟩, ⟨14, true, (291321/1000000)⟩, ⟨29, true, (33409/250000)⟩, ⟨145, true, (171963/500000)⟩, ⟨18, true, (210607/500000)⟩, ⟨457, true, (78963/500000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨135, false, (105989/125000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (8603090331/15625000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 40, 44, 46, 49, 54, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [46, 1, 71, 16, 82, 38, 77], ⟨17, true, (127893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [47, 2, 72, 17, 37, 76], ⟨79, true, (47843/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [48, 3, 73, 18, 43, 51], ⟨247, false, (625199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [46, 63, 65, 42, 48, 14], ⟨347, false, (20527/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [46, 62, 6, 66, 26, 16, 25], ⟨37, true, (36791/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [47, 63, 7, 67, 85, 5, 25], ⟨67, true, (2323/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [48, 64, 8, 68, 85, 44, 81], ⟨78, true, (98893/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 65, 9, 69, 68, 66, 32], ⟨678, true, (107881/1000000)⟩⟩]
def state62 : List Endpoint := [⟨678, true, (107881/1000000)⟩, ⟨78, true, (98893/250000)⟩, ⟨67, true, (2323/12500)⟩, ⟨37, true, (36791/100000)⟩, ⟨347, false, (20527/40000)⟩, ⟨247, false, (625199/1000000)⟩, ⟨79, true, (47843/500000)⟩, ⟨17, true, (127893/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 65, 66, 18, 45, 13, 71], ⟨457, true, (79027/500000)⟩⟩, ⟨.polynomial 0, [4, 7, 74], ⟨39, true, (139149/250000)⟩⟩, ⟨.polynomial 48, [38, 8, 12], ⟨49, true, (61757/125000)⟩⟩, ⟨.polynomial 49, [89, 10, 71], ⟨15, true, (313893/1000000)⟩⟩, ⟨.polynomial 50, [12, 88, 71], ⟨18, true, (423187/1000000)⟩⟩, ⟨.polynomial 51, [7, 11, 70], ⟨69, true, (187263/500000)⟩⟩, ⟨.polynomial 52, [87, 86, 19], ⟨245, true, (34751/100000)⟩⟩, ⟨.polynomial 69, [88, 46, 19], ⟨247, true, (436509/1000000)⟩⟩]
def state63 : List Endpoint := [⟨247, true, (436509/1000000)⟩, ⟨245, true, (34751/100000)⟩, ⟨69, true, (187263/500000)⟩, ⟨18, true, (423187/1000000)⟩, ⟨15, true, (313893/1000000)⟩, ⟨49, true, (61757/125000)⟩, ⟨39, true, (139149/250000)⟩, ⟨457, true, (79027/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 83, [89, 31, 40], ⟨249, true, (695233/1000000)⟩⟩, ⟨.polynomial 53, [47, 84, 21], ⟨347, true, (87587/250000)⟩⟩, ⟨.polynomial 54, [85, 25, 10], ⟨378, true, (32893/100000)⟩⟩, ⟨.polynomial 55, [26, 85, 44], ⟨389, true, (39639/100000)⟩⟩, ⟨.polynomial 56, [11, 82, 80], ⟨145, true, (172027/500000)⟩⟩, ⟨.polynomial 1, [83, 23, 79], ⟨149, true, (336417/1000000)⟩⟩, ⟨.polynomial 57, [32, 80, 79], ⟨169, true, (295881/1000000)⟩⟩, ⟨.polynomial 58, [49, 81, 24], ⟨189, true, (45231/125000)⟩⟩]
def state64 : List Endpoint := [⟨189, true, (45231/125000)⟩, ⟨169, true, (295881/1000000)⟩, ⟨149, true, (336417/1000000)⟩, ⟨145, true, (172027/500000)⟩, ⟨389, true, (39639/100000)⟩, ⟨378, true, (32893/100000)⟩, ⟨347, true, (87587/250000)⟩, ⟨249, true, (695233/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 4, [47, 53, 106, 7, 74], ⟨29, true, (67231/500000)⟩⟩, ⟨.polynomial 71, [60, 89, 104, 4, 80], ⟨148, true, (89191/500000)⟩⟩, ⟨.polynomial 59, [38, 5, 14, 95, 70], ⟨14, true, (58343/200000)⟩⟩, ⟨.polynomial 89, [100, 52, 42, 88, 33], ⟨268, true, (130941/1000000)⟩⟩, ⟨.polynomial 61, [107, 62, 103, 92, 80], ⟨489, true, (111061/1000000)⟩⟩, ⟨.polynomial 72, [4, 30, 104, 100, 75], ⟨79, true, (47911/500000)⟩⟩, ⟨.polynomial 73, [13, 87, 101, 54, 47], ⟨479, true, (150621/1000000)⟩⟩, ⟨.polynomial 62, [105, 17, 11, 64, 50, 107, 77], ⟨36, true, (83979/500000)⟩⟩]
def state65 : List Endpoint := [⟨36, true, (83979/500000)⟩, ⟨479, true, (150621/1000000)⟩, ⟨79, true, (47911/500000)⟩, ⟨489, true, (111061/1000000)⟩, ⟨268, true, (130941/1000000)⟩, ⟨14, true, (58343/200000)⟩, ⟨148, true, (89191/500000)⟩, ⟨29, true, (67231/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 91, [96, 2, 3, 110, 95, 25, 35], ⟨589, true, (115881/1000000)⟩⟩, ⟨.polynomial 63, [20, 48, 9, 66, 110, 5, 84], ⟨126, true, (274853/1000000)⟩⟩, ⟨.polynomial 74, [57, 101, 107, 29, 114, 66, 30], ⟨26, true, (179429/1000000)⟩⟩, ⟨.polynomial 24, [100, 53, 106, 104, 54, 97, 77], ⟨237, true, (64627/250000)⟩⟩, ⟨.polynomial 25, [93, 54, 107, 63, 51, 98, 78], ⟨267, true, (49889/250000)⟩⟩, ⟨.polynomial 65, [111, 61, 17, 110, 56, 98, 83], ⟨346, true, (56227/500000)⟩⟩, ⟨.polynomial 75, [120, 7, 115, 22, 13, 100, 41], ⟨129, true, (138797/1000000)⟩⟩, ⟨.polynomial 26, [120, 101, 27, 21, 51, 30, 83], ⟨47, true, (12427/50000)⟩⟩]
def state66 : List Endpoint := [⟨47, true, (12427/50000)⟩, ⟨129, true, (138797/1000000)⟩, ⟨346, true, (56227/500000)⟩, ⟨267, true, (49889/250000)⟩, ⟨237, true, (64627/250000)⟩, ⟨26, true, (179429/1000000)⟩, ⟨126, true, (274853/1000000)⟩, ⟨589, true, (115881/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨47, true, (12427/50000)⟩, ⟨129, true, (138797/1000000)⟩, ⟨346, true, (56227/500000)⟩, ⟨267, true, (49889/250000)⟩, ⟨237, true, (64627/250000)⟩, ⟨26, true, (179429/1000000)⟩, ⟨126, true, (274853/1000000)⟩, ⟨589, true, (115881/1000000)⟩, ⟨36, true, (83979/500000)⟩, ⟨79, true, (47911/500000)⟩, ⟨489, true, (111061/1000000)⟩, ⟨268, true, (130941/1000000)⟩, ⟨14, true, (58343/200000)⟩, ⟨148, true, (89191/500000)⟩, ⟨29, true, (67231/500000)⟩, ⟨169, true, (295881/1000000)⟩, ⟨149, true, (336417/1000000)⟩, ⟨145, true, (172027/500000)⟩, ⟨378, true, (32893/100000)⟩, ⟨249, true, (695233/1000000)⟩, ⟨245, true, (34751/100000)⟩, ⟨18, true, (423187/1000000)⟩, ⟨15, true, (313893/1000000)⟩, ⟨49, true, (61757/125000)⟩, ⟨39, true, (139149/250000)⟩, ⟨457, true, (79027/500000)⟩, ⟨678, true, (107881/1000000)⟩, ⟨67, true, (2323/12500)⟩, ⟨37, true, (36791/100000)⟩, ⟨247, false, (625199/1000000)⟩, ⟨17, true, (127893/1000000)⟩, ⟨16, true, (237187/1000000)⟩, ⟨789, true, (143391/1000000)⟩, ⟨467, true, (29043/200000)⟩, ⟨368, true, (128049/1000000)⟩, ⟨478, true, (133061/1000000)⟩, ⟨134, false, (328037/500000)⟩, ⟨139, true, (176871/500000)⟩, ⟨349, true, (13221/31250)⟩, ⟨269, true, (192147/500000)⟩, ⟨34, true, (186083/500000)⟩, ⟨24, true, (1459/4000)⟩, ⟨278, false, (31883/50000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨129, false, (12629490397/25000000000)⟩, ⟨128, false, (819965725153/1000000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (56837892813/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 25, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39, 40, 41, 44, 47, 49, 51, 53, 54, 55, 62, 63, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 27, [79, 15, 10, 31, 23, 60, 52], ⟨146, true, (177707/1000000)⟩⟩, ⟨.polynomial 77, [42, 60, 20, 31, 15, 64, 56], ⟨127, true, (32449/200000)⟩⟩, ⟨.polynomial 86, [42, 61, 40, 32, 26, 65, 57], ⟨137, true, (168407/1000000)⟩⟩, ⟨.polynomial 28, [82, 62, 13, 33, 78, 66, 58], ⟨178, true, (125503/1000000)⟩⟩, ⟨.polynomial 78, [20, 38, 41, 66, 42, 64, 40], ⟨689, true, (7031/40000)⟩⟩, ⟨.polynomial 87, [78, 37, 44, 40, 24, 31, 47], ⟨469, true, (8749/40000)⟩⟩, ⟨.polynomial 32, [11, 86, 79], ⟨24, true, (365429/1000000)⟩⟩, ⟨.polynomial 66, [15, 87, 9], ⟨34, true, (93353/250000)⟩⟩]
def state67 : List Endpoint := [⟨34, true, (93353/250000)⟩, ⟨24, true, (365429/1000000)⟩, ⟨469, true, (8749/40000)⟩, ⟨689, true, (7031/40000)⟩, ⟨178, true, (125503/1000000)⟩, ⟨137, true, (168407/1000000)⟩, ⟨127, true, (32449/200000)⟩, ⟨146, true, (177707/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 79, [36, 17, 74], ⟨39, true, (139183/250000)⟩⟩, ⟨.polynomial 35, [36, 18, 67], ⟨69, true, (187331/500000)⟩⟩, ⟨.polynomial 36, [14, 82, 76], ⟨239, true, (111127/250000)⟩⟩, ⟨.polynomial 80, [84, 17, 10], ⟨124, true, (13639/25000)⟩⟩, ⟨.polynomial 38, [85, 15, 45], ⟨247, true, (437771/1000000)⟩⟩, ⟨.polynomial 88, [86, 63, 7], ⟨269, false, (281523/500000)⟩⟩, ⟨.polynomial 88, [87, 53, 8], ⟨249, true, (696019/1000000)⟩⟩, ⟨.polynomial 39, [18, 26, 41], ⟨278, true, (219189/500000)⟩⟩]
def state68 : List Endpoint := [⟨278, true, (219189/500000)⟩, ⟨249, true, (696019/1000000)⟩, ⟨269, false, (281523/500000)⟩, ⟨247, true, (437771/1000000)⟩, ⟨124, true, (13639/25000)⟩, ⟨239, true, (111127/250000)⟩, ⟨69, true, (187331/500000)⟩, ⟨39, true, (139183/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 40, [19, 88, 74], ⟨269, true, (96389/250000)⟩⟩, ⟨.polynomial 92, [0, 64, 12], ⟨268, false, (1959/6250)⟩⟩, ⟨.polynomial 90, [20, 85, 12], ⟨349, true, (424179/1000000)⟩⟩, ⟨.polynomial 41, [16, 85, 78], ⟨139, true, (354407/1000000)⟩⟩, ⟨.polynomial 45, [42], ⟨13, true, (313893/1000000)⟩⟩, ⟨.polynomial 68, [38], ⟨134, false, (327973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [79, 95, 102, 27, 52, 20, 85], ⟨167, true, (110039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 84, 53, 101, 102, 88, 36], ⟨478, true, (3327/25000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (3327/25000)⟩, ⟨167, true, (110039/1000000)⟩, ⟨134, false, (327973/500000)⟩, ⟨13, true, (313893/1000000)⟩, ⟨139, true, (354407/1000000)⟩, ⟨349, true, (424179/1000000)⟩, ⟨268, false, (1959/6250)⟩, ⟨269, true, (96389/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 23, 30, 97, 72, 68], ⟨169, false, (114163/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 58, 28, 98, 99, 94, 43], ⟨368, true, (25619/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [76, 20, 9, 99, 76], ⟨469, false, (79243/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [76, 87, 38, 33, 47, 44, 92], ⟨456, true, (161957/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [77, 88, 39, 34, 15, 91, 4], ⟨467, true, (72769/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [15, 87, 101, 32, 11, 76], ⟨278, false, (318783/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 88, 102, 33, 15, 24], ⟨479, true, (151091/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [17, 89, 103, 34, 102, 26], ⟨789, true, (143663/1000000)⟩⟩]
def state70 : List Endpoint := [⟨789, true, (143663/1000000)⟩, ⟨479, true, (151091/1000000)⟩, ⟨278, false, (318783/500000)⟩, ⟨467, true, (72769/500000)⟩, ⟨456, true, (161957/1000000)⟩, ⟨469, false, (79243/200000)⟩, ⟨368, true, (25619/200000)⟩, ⟨169, false, (114163/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨789, true, (143663/1000000)⟩, ⟨479, true, (151091/1000000)⟩, ⟨278, false, (318783/500000)⟩, ⟨467, true, (72769/500000)⟩, ⟨456, true, (161957/1000000)⟩, ⟨469, false, (79243/200000)⟩, ⟨368, true, (25619/200000)⟩, ⟨169, false, (114163/250000)⟩, ⟨478, true, (3327/25000)⟩, ⟨167, true, (110039/1000000)⟩, ⟨134, false, (327973/500000)⟩, ⟨13, true, (313893/1000000)⟩, ⟨139, true, (354407/1000000)⟩, ⟨349, true, (424179/1000000)⟩, ⟨269, true, (96389/250000)⟩, ⟨278, true, (219189/500000)⟩, ⟨124, true, (13639/25000)⟩, ⟨239, true, (111127/250000)⟩, ⟨69, true, (187331/500000)⟩, ⟨39, true, (139183/250000)⟩, ⟨34, true, (93353/250000)⟩, ⟨24, true, (365429/1000000)⟩, ⟨469, true, (8749/40000)⟩, ⟨689, true, (7031/40000)⟩, ⟨178, true, (125503/1000000)⟩, ⟨146, true, (177707/1000000)⟩, ⟨47, true, (12427/50000)⟩, ⟨129, true, (138797/1000000)⟩, ⟨237, true, (64627/250000)⟩, ⟨26, true, (179429/1000000)⟩, ⟨589, true, (115881/1000000)⟩, ⟨268, true, (130941/1000000)⟩, ⟨14, true, (58343/200000)⟩, ⟨29, true, (67231/500000)⟩, ⟨145, true, (172027/500000)⟩, ⟨18, true, (423187/1000000)⟩, ⟨457, true, (79027/500000)⟩, ⟨248, true, (123987/1000000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨124, false, (53430685387/62500000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨58, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55536006101/125000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 36, 37, 39, 43, 44, 46, 49, 53, 57, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [41, 23, 14, 31, 71, 35, 67], ⟨16, true, (23853/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [42, 1, 63, 16, 72, 36, 68], ⟨17, true, (128103/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [43, 2, 64, 17, 35, 67], ⟨79, true, (11983/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [44, 3, 65, 18, 40, 45], ⟨247, false, (624927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 56, 58, 40, 44, 14], ⟨347, false, (51309/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [43, 55, 6, 59, 25, 16, 24], ⟨37, true, (368537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 56, 7, 60, 76, 5, 24], ⟨67, true, (93317/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 57, 8, 61, 60, 58, 30], ⟨678, true, (107959/1000000)⟩⟩]
def state71 : List Endpoint := [⟨678, true, (107959/1000000)⟩, ⟨67, true, (93317/500000)⟩, ⟨37, true, (368537/1000000)⟩, ⟨347, false, (51309/100000)⟩, ⟨247, false, (624927/1000000)⟩, ⟨79, true, (11983/125000)⟩, ⟨17, true, (128103/1000000)⟩, ⟨16, true, (23853/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 57, 58, 17, 42, 12, 63], ⟨457, true, (39543/250000)⟩⟩, ⟨.polynomial 0, [3, 6, 66], ⟨39, true, (557401/1000000)⟩⟩, ⟨.polynomial 48, [36, 7, 11], ⟨49, true, (99099/200000)⟩⟩, ⟨.polynomial 49, [79, 9, 63], ⟨15, true, (314103/1000000)⟩⟩, ⟨.polynomial 50, [11, 78, 63], ⟨18, true, (42453/100000)⟩⟩, ⟨.polynomial 51, [6, 10, 62], ⟨69, true, (187749/500000)⟩⟩, ⟨.polynomial 83, [77, 28, 36], ⟨249, true, (697281/1000000)⟩⟩, ⟨.polynomial 54, [74, 21, 7], ⟨378, true, (164527/500000)⟩⟩]
def state72 : List Endpoint := [⟨378, true, (164527/500000)⟩, ⟨249, true, (697281/1000000)⟩, ⟨69, true, (187749/500000)⟩, ⟨18, true, (42453/100000)⟩, ⟨15, true, (314103/1000000)⟩, ⟨49, true, (99099/200000)⟩, ⟨39, true, (557401/1000000)⟩, ⟨457, true, (39543/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [22, 74, 39], ⟨389, true, (39687/100000)⟩⟩, ⟨.polynomial 56, [8, 71, 69], ⟨145, true, (86043/250000)⟩⟩, ⟨.polynomial 1, [72, 19, 68], ⟨149, true, (337091/1000000)⟩⟩, ⟨.polynomial 57, [28, 69, 68], ⟨169, true, (296039/1000000)⟩⟩, ⟨.polynomial 58, [44, 70, 20], ⟨189, true, (181083/500000)⟩⟩, ⟨.polynomial 4, [42, 48, 92, 6, 64], ⟨29, true, (8449/62500)⟩⟩, ⟨.polynomial 71, [54, 78, 91, 4, 70], ⟨148, true, (178483/1000000)⟩⟩, ⟨.polynomial 89, [86, 46, 37, 76, 28], ⟨268, true, (32939/250000)⟩⟩]
def state73 : List Endpoint := [⟨268, true, (32939/250000)⟩, ⟨148, true, (178483/1000000)⟩, ⟨29, true, (8449/62500)⟩, ⟨189, true, (181083/500000)⟩, ⟨169, true, (296039/1000000)⟩, ⟨149, true, (337091/1000000)⟩, ⟨145, true, (86043/250000)⟩, ⟨389, true, (39687/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 61, [93, 54, 89, 80, 69], ⟨489, true, (111179/1000000)⟩⟩, ⟨.polynomial 72, [3, 25, 90, 87, 66], ⟨79, true, (47991/500000)⟩⟩, ⟨.polynomial 62, [90, 12, 9, 55, 43, 92, 67], ⟨36, true, (168581/1000000)⟩⟩, ⟨.polynomial 63, [14, 41, 6, 56, 94, 3, 71], ⟨126, true, (55299/200000)⟩⟩, ⟨.polynomial 74, [49, 87, 91, 22, 98, 56, 23], ⟨26, true, (17989/100000)⟩⟩, ⟨.polynomial 24, [86, 45, 91, 90, 46, 83, 67], ⟨237, true, (64807/250000)⟩⟩, ⟨.polynomial 25, [79, 46, 92, 55, 44, 84, 68], ⟨267, true, (40079/200000)⟩⟩, ⟨.polynomial 65, [95, 53, 14, 94, 48, 84, 72], ⟨346, true, (112703/1000000)⟩⟩]
def state74 : List Endpoint := [⟨346, true, (112703/1000000)⟩, ⟨267, true, (40079/200000)⟩, ⟨237, true, (64807/250000)⟩, ⟨26, true, (17989/100000)⟩, ⟨126, true, (55299/200000)⟩, ⟨36, true, (168581/1000000)⟩, ⟨79, true, (47991/500000)⟩, ⟨489, true, (111179/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨346, true, (112703/1000000)⟩, ⟨267, true, (40079/200000)⟩, ⟨237, true, (64807/250000)⟩, ⟨26, true, (17989/100000)⟩, ⟨126, true, (55299/200000)⟩, ⟨36, true, (168581/1000000)⟩, ⟨79, true, (47991/500000)⟩, ⟨489, true, (111179/1000000)⟩, ⟨268, true, (32939/250000)⟩, ⟨148, true, (178483/1000000)⟩, ⟨169, true, (296039/1000000)⟩, ⟨149, true, (337091/1000000)⟩, ⟨145, true, (86043/250000)⟩, ⟨378, true, (164527/500000)⟩, ⟨249, true, (697281/1000000)⟩, ⟨15, true, (314103/1000000)⟩, ⟨49, true, (99099/200000)⟩, ⟨39, true, (557401/1000000)⟩, ⟨457, true, (39543/250000)⟩, ⟨678, true, (107959/1000000)⟩, ⟨37, true, (368537/1000000)⟩, ⟨247, false, (624927/1000000)⟩, ⟨17, true, (128103/1000000)⟩, ⟨16, true, (23853/100000)⟩, ⟨789, true, (143663/1000000)⟩, ⟨278, false, (318783/500000)⟩, ⟨467, true, (72769/500000)⟩, ⟨368, true, (25619/200000)⟩, ⟨478, true, (3327/25000)⟩, ⟨134, false, (327973/500000)⟩, ⟨139, true, (354407/1000000)⟩, ⟨349, true, (424179/1000000)⟩, ⟨269, true, (96389/250000)⟩, ⟨34, true, (93353/250000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨145, false, (69463993899/125000000000)⟩, ⟨345, false, (28641803341/62500000000)⟩, ⟨289, false, (874771/1000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨89, false, (435661/500000)⟩, ⟨15, false, (78711352993/125000000000)⟩, ⟨49, false, (83418283547/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 34, 35, 38, 40, 42, 44, 45, 46, 52, 70, 71, 72, 73, 74, 76, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 98, 100, 101, 102] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 27, [58, 10, 7, 23, 16, 44, 39], ⟨146, true, (89057/500000)⟩⟩, ⟨.polynomial 86, [34, 44, 32, 23, 18, 48, 42], ⟨137, true, (10557/62500)⟩⟩, ⟨.polynomial 78, [13, 29, 32, 48, 33, 46, 31], ⟨689, true, (35243/200000)⟩⟩, ⟨.polynomial 87, [57, 27, 35, 31, 17, 22, 28], ⟨469, true, (219503/1000000)⟩⟩, ⟨.polynomial 32, [7, 63, 58], ⟨24, true, (36589/100000)⟩⟩, ⟨.polynomial 66, [10, 64, 5], ⟨34, true, (93571/250000)⟩⟩, ⟨.polynomial 79, [26, 12, 55], ⟨39, true, (557519/1000000)⟩⟩, ⟨.polynomial 80, [61, 11, 6], ⟨124, true, (547609/1000000)⟩⟩]
def state75 : List Endpoint := [⟨124, true, (547609/1000000)⟩, ⟨39, true, (557519/1000000)⟩, ⟨34, true, (93571/250000)⟩, ⟨24, true, (36589/100000)⟩, ⟨469, true, (219503/1000000)⟩, ⟨689, true, (35243/200000)⟩, ⟨137, true, (10557/62500)⟩, ⟨146, true, (89057/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 88, [62, 46, 4], ⟨269, false, (140567/250000)⟩⟩, ⟨.polynomial 88, [63, 41, 5], ⟨249, true, (698059/1000000)⟩⟩, ⟨.polynomial 40, [11, 63, 52], ⟨269, true, (77279/200000)⟩⟩, ⟨.polynomial 92, [0, 48, 8], ⟨268, false, (312161/1000000)⟩⟩, ⟨.polynomial 92, [20, 1, 9], ⟨289, true, (347183/500000)⟩⟩, ⟨.polynomial 90, [13, 63, 9], ⟨349, true, (212603/500000)⟩⟩, ⟨.polynomial 41, [12, 63, 57], ⟨139, true, (11091/31250)⟩⟩, ⟨.polynomial 45, [30], ⟨13, true, (314103/1000000)⟩⟩]
def state76 : List Endpoint := [⟨13, true, (314103/1000000)⟩, ⟨139, true, (11091/31250)⟩, ⟨349, true, (212603/500000)⟩, ⟨289, true, (347183/500000)⟩, ⟨268, false, (312161/1000000)⟩, ⟨269, true, (77279/200000)⟩, ⟨249, true, (698059/1000000)⟩, ⟨269, false, (140567/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 68, [28], ⟨134, false, (163957/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 62, 39, 74, 75, 65, 26], ⟨478, true, (26619/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 44, 19, 72, 73, 70, 31], ⟨368, true, (2002/15625)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [10, 61, 72, 20, 7, 56], ⟨278, false, (318513/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [11, 62, 73, 21, 10, 16], ⟨479, true, (75883/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [12, 63, 74, 22, 8, 18], ⟨789, true, (28799/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [57, 67, 69, 40, 58, 5], ⟨347, false, (128253/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 66, 2, 70, 17, 7, 16], ⟨37, true, (368971/1000000)⟩⟩]
def state77 : List Endpoint := [⟨37, true, (368971/1000000)⟩, ⟨347, false, (128253/250000)⟩, ⟨789, true, (28799/200000)⟩, ⟨479, true, (75883/500000)⟩, ⟨278, false, (318513/500000)⟩, ⟨368, true, (2002/15625)⟩, ⟨478, true, (26619/200000)⟩, ⟨134, false, (163957/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨37, true, (368971/1000000)⟩, ⟨347, false, (128253/250000)⟩, ⟨789, true, (28799/200000)⟩, ⟨479, true, (75883/500000)⟩, ⟨278, false, (318513/500000)⟩, ⟨368, true, (2002/15625)⟩, ⟨478, true, (26619/200000)⟩, ⟨134, false, (163957/250000)⟩, ⟨139, true, (11091/31250)⟩, ⟨349, true, (212603/500000)⟩, ⟨269, true, (77279/200000)⟩, ⟨124, true, (547609/1000000)⟩, ⟨24, true, (36589/100000)⟩, ⟨469, true, (219503/1000000)⟩, ⟨689, true, (35243/200000)⟩, ⟨146, true, (89057/500000)⟩, ⟨237, true, (64807/250000)⟩, ⟨149, false, (257292978273/500000000000)⟩, ⟨249, false, (874771/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 16, 19, 20, 21, 23, 26, 58, 62, 66, 67, 68, 70, 71, 73, 75, 77, 78, 80, 81, 83] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [17, 20, 3, 23, 22, 21, 14], ⟨678, true, (108039/1000000)⟩⟩, ⟨.polynomial 83, [28, 11, 14], ⟨249, true, (349449/500000)⟩⟩, ⟨.polynomial 54, [27, 7, 1], ⟨378, true, (329167/1000000)⟩⟩, ⟨.polynomial 1, [26, 6, 23], ⟨149, true, (168883/500000)⟩⟩, ⟨.polynomial 74, [16, 29, 31, 4, 34, 20, 5], ⟨26, true, (18021/100000)⟩⟩, ⟨.polynomial 25, [24, 16, 31, 20, 15, 28, 22], ⟨267, true, (20099/100000)⟩⟩, ⟨.polynomial 78, [2, 11, 14, 28, 15, 27, 13], ⟨689, true, (176613/1000000)⟩⟩, ⟨.polynomial 87, [34, 9, 17, 13, 5, 6, 11], ⟨469, true, (55071/250000)⟩⟩]
def state78 : List Endpoint := [⟨469, true, (55071/250000)⟩, ⟨689, true, (176613/1000000)⟩, ⟨267, true, (20099/100000)⟩, ⟨26, true, (18021/100000)⟩, ⟨149, true, (168883/500000)⟩, ⟨378, true, (329167/1000000)⟩, ⟨249, true, (349449/500000)⟩, ⟨678, true, (108039/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 32, [3, 38, 35], ⟨24, true, (36621/100000)⟩⟩, ⟨.polynomial 88, [36, 27, 1], ⟨269, false, (561487/1000000)⟩⟩, ⟨.polynomial 88, [37, 20, 2], ⟨249, true, (699679/1000000)⟩⟩, ⟨.polynomial 40, [5, 37, 30], ⟨269, true, (38699/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [2, 31, 38, 6, 1, 4], ⟨479, true, (76187/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [30, 33, 0, 36, 35, 34, 6], ⟨678, true, (108111/1000000)⟩⟩]
def state79 : List Endpoint := [⟨678, true, (108111/1000000)⟩, ⟨479, true, (76187/500000)⟩, ⟨269, true, (38699/100000)⟩, ⟨249, true, (699679/1000000)⟩, ⟨269, false, (561487/1000000)⟩, ⟨24, true, (36621/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-36621/100000),[])]
def factor1 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-38699/100000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-329167/1000000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-108111/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[0]), ((-64339/500000),[])]
def factor16 : Polynomial := [(1,[1]), ((-125229/1000000),[])]
def factor17 : Polynomial := [(-1,[3]), ((740163/1000000),[])]
def factor18 : Polynomial := [(-1,[1]), ((204427/500000),[])]
def factor19 : Polynomial := [(1,[3]), ((-13289/31250),[])]
def factor20 : Polynomial := [(-1,[0]), ((14049/31250),[])]
def factor21 : Polynomial := [(-1,[4]), ((105989/125000),[])]
def factor22 : Polynomial := [(1,[7]), ((-9109/40000),[])]
def factor23 : Polynomial := [(-1,[9]), ((422253/500000),[])]
def factor24 : Polynomial := [(-1,[8]), ((545889/1000000),[])]
def factor25 : Polynomial := [(-1,[10]), (1,[])]
def factor26 : Polynomial := [(-1,[13]), (1,[])]
def factor27 : Polynomial := [(-1,[2]), ((105989/125000),[])]
def factor28 : Polynomial := [(1,[11]), ((-64339/500000),[])]
def factor29 : Polynomial := [(1,[2]), ((-112863/200000),[])]
def factor30 : Polynomial := [(1,[8]), ((-109109/500000),[])]
def factor31 : Polynomial := [(1,[9]), ((-143771/250000),[])]
def factor32 : Polynomial := [(1,[5]), ((-550439/1000000),[])]
def factor33 : Polynomial := [(1,[6]), ((-506761/1000000),[])]
def factor34 : Polynomial := [(-1,[5]), ((174263/200000),[])]
def factor35 : Polynomial := [(1,[12]), ((-125229/1000000),[])]
def factor36 : Polynomial := [(-1,[11]), ((57659/125000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36], [(1,[15, 16]), (61,[16, 17]), (12,[18, 19]), (2,[20, 21]), (43,[16, 22]), (71,[16, 23]), (2,[15, 24]), (72,[20, 25]), (100,[18, 26]), (12,[27, 22]), (90,[27, 23]), (6,[27, 28]), (72,[29, 26]), (57,[19, 30]), (2,[21, 31]), (69,[32, 33]), (35,[32, 24]), (12,[34, 30]), (69,[32, 25]), (10,[34, 35]), (38,[33, 26]), (38,[22, 35]), (9,[24, 36]), (9,[31, 25]), (1,[0]), (72,[1]), (2,[2]), (72,[3]), (72,[4]), (29,[5]), (71,[6]), (12,[7]), (6,[8]), (72,[9]), (57,[10]), (69,[11]), (10,[12]), (3,[13]), (9,[14])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, true, (36621/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((36621/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (38699/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((38699/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (329167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((329167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (108111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((108111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (64339/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (125229/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (740163/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (204427/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (13289/31250) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (14049/31250) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (105989/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (9109/40000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (422253/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (545889/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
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
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (105989/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (64339/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (112863/200000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (109109/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (143771/250000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (550439/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (506761/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (174263/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (125229/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (57659/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact weighted_false p hbox hs hstate79


end Stage2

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmpmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmppmp
