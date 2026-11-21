module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRppmmmpmm

/-! The scalar contradiction of the CR/FS route BoundsRppmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmmpmmp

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,1,8) true, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((2560158857331/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27787714116819/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4657801057/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((33218975883/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-4271818031/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((40271407/630010000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-9523847716079/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-10509462809939/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-8107650753/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-35800267353/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((28157604227/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((18147/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-27015769423/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,1,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,1,8,9⟩) ht18
      (by decide : Plucker.infer ⟨7,0,1,8,9⟩ tb18 = some (Bracket.fact (7,1,8) true))
  let tb19 := (Bracket.fact (7,1,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43404636719/63001000000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨489, false, (21575032871/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨129, false, (342488646781/1000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51358157237/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨37, false, (41549840277/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52479757263/63001000000)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨24, false, (173179770620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨249, true, (53330403339/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (4657801057/50000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨29, true, (23730531/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43404636719/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43404636719/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (21575032871/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((21575032871/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (37119792582883/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((37119792582883/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (380177/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((380177/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (380177/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((380177/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (342488646781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((342488646781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (463308243703/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((463308243703/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (41549840277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((41549840277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52479757263/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52479757263/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (171505956620983/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171505956620983/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (173179770620983/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((173179770620983/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (108214805383579/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-108214805383579/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (53330403339/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-53330403339/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (4657801057/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4657801057/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (26887709272497/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-26887709272497/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (108214805383579/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-108214805383579/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (23730531/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-23730531/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (11642842763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11642842763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (1,[69, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 3 4 7 9
def clause : Clause := [[(-1,[347, 129]), (-1,[479, 123]), (-1,[379, 124]), (1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (-1,[457, 239]), (-1,[257, 349]), (1,[247, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (-1,[349, 257]), (1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 69, 29], ⟨89, true, (69789/250000)⟩⟩, ⟨.polynomial 1, [88, 73, 86, 80, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [82, 70, 81, 75, 20], ⟨37, true, (41433/200000)⟩⟩, ⟨.polynomial 3, [90, 67, 87, 70, 30], ⟨123, true, (1893/15625)⟩⟩, ⟨.polynomial 4, [91, 56, 82, 71, 29], ⟨239, true, (149239/1000000)⟩⟩, ⟨.polynomial 5, [58, 45, 57, 46, 14], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [79, 65, 78, 66, 32], ⟨578, true, (132431/1000000)⟩⟩, ⟨.polynomial 7, [81, 41, 79, 44, 8], ⟨59, true, (55501/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (55501/500000)⟩, ⟨578, true, (132431/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨239, true, (149239/1000000)⟩, ⟨123, true, (1893/15625)⟩, ⟨37, true, (41433/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨89, true, (69789/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 63, 84, 4, 24], ⟨13, true, (561/5000)⟩⟩, ⟨.polynomial 9, [93, 46, 80, 70, 20], ⟨15, true, (35581/250000)⟩⟩, ⟨.polynomial 10, [88, 50, 81, 62, 30], ⟨139, true, (20723/200000)⟩⟩, ⟨.polynomial 11, [63, 48, 0, 53, 16], ⟨149, true, (98511/1000000)⟩⟩, ⟨.polynomial 12, [64, 40, 59, 6, 14], ⟨379, true, (4259/31250)⟩⟩, ⟨.polynomial 13, [83, 75, 42, 99, 12, 76, 28], ⟨69, true, (5621/40000)⟩⟩, ⟨.polynomial 14, [67, 72, 8, 10, 1, 78, 22], ⟨127, true, (37699/250000)⟩⟩, ⟨.polynomial 15, [92, 72, 58, 98, 87, 78, 36], ⟨256, true, (131659/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (131659/1000000)⟩, ⟨127, true, (37699/250000)⟩, ⟨69, true, (5621/40000)⟩, ⟨379, true, (4259/31250)⟩, ⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨15, true, (35581/250000)⟩, ⟨13, true, (561/5000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 3, 60, 11, 76, 68, 21], ⟨247, true, (6779/50000)⟩⟩, ⟨.polynomial 17, [65, 5, 45, 72, 64, 58, 20], ⟨379, true, (156673/1000000)⟩⟩, ⟨.polynomial 18, [103, 57, 90, 81, 16, 63, 31], ⟨46, true, (6139/50000)⟩⟩, ⟨.polynomial 19, [86, 54, 71, 79, 14, 63, 33], ⟨357, true, (59537/500000)⟩⟩, ⟨.polynomial 20, [100, 50, 12, 70, 98, 56, 25], ⟨67, true, (116723/1000000)⟩⟩, ⟨.polynomial 21, [101, 52, 1, 91, 94, 70, 44], ⟨568, true, (29327/250000)⟩⟩, ⟨.polynomial 22, [103, 55, 98, 4, 13, 16, 31], ⟨79, true, (3401/31250)⟩⟩, ⟨.polynomial 23, [90, 56, 87, 5, 19, 17, 32], ⟨279, true, (77333/500000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (77333/500000)⟩, ⟨79, true, (3401/31250)⟩, ⟨568, true, (29327/250000)⟩, ⟨67, true, (116723/1000000)⟩, ⟨357, true, (59537/500000)⟩, ⟨46, true, (6139/50000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨247, true, (6779/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [109, 52, 84, 23, 97, 80, 24], ⟨27, true, (22601/200000)⟩⟩, ⟨.polynomial 25, [80, 53, 66, 72, 78, 57, 27], ⟨137, true, (170001/1000000)⟩⟩, ⟨.polynomial 26, [80, 54, 76, 64, 79, 55, 30], ⟨467, true, (51173/500000)⟩⟩, ⟨.polynomial 27, [2, 100, 87], ⟨25, true, (59801/200000)⟩⟩, ⟨.polynomial 28, [101, 46, 21], ⟨78, false, (81383/125000)⟩⟩, ⟨.polynomial 29, [8, 99, 60], ⟨78, true, (302723/1000000)⟩⟩, ⟨.polynomial 30, [100, 16, 59], ⟨89, true, (13061/40000)⟩⟩, ⟨.polynomial 31, [15, 88, 9], ⟨258, true, (341967/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (341967/1000000)⟩, ⟨89, true, (13061/40000)⟩, ⟨78, true, (302723/1000000)⟩, ⟨78, false, (81383/125000)⟩, ⟨25, true, (59801/200000)⟩, ⟨467, true, (51173/500000)⟩, ⟨137, true, (170001/1000000)⟩, ⟨27, true, (22601/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨258, true, (341967/1000000)⟩, ⟨89, true, (13061/40000)⟩, ⟨78, true, (302723/1000000)⟩, ⟨78, false, (81383/125000)⟩, ⟨25, true, (59801/200000)⟩, ⟨467, true, (51173/500000)⟩, ⟨137, true, (170001/1000000)⟩, ⟨27, true, (22601/200000)⟩, ⟨279, true, (77333/500000)⟩, ⟨79, true, (3401/31250)⟩, ⟨67, true, (116723/1000000)⟩, ⟨357, true, (59537/500000)⟩, ⟨46, true, (6139/50000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨247, true, (6779/50000)⟩, ⟨127, true, (37699/250000)⟩, ⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨15, true, (35581/250000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨239, true, (149239/1000000)⟩, ⟨37, true, (41433/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (53330403339/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨29, true, (23730531/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 21, 22, 26, 27, 29, 30, 32, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 58, 60, 61, 62, 63, 67, 69, 71, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 87, 89, 90, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 116, 119] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [64, 8, 47], ⟨259, true, (170333/500000)⟩⟩, ⟨.polynomial 33, [31, 60, 52], ⟨359, true, (406823/1000000)⟩⟩, ⟨.polynomial 34, [62, 59, 7], ⟨347, true, (144173/500000)⟩⟩, ⟨.polynomial 35, [31, 16, 22], ⟨347, false, (138821/250000)⟩⟩, ⟨.polynomial 36, [9, 23, 49], ⟨469, true, (59717/200000)⟩⟩, ⟨.polynomial 37, [60, 8], ⟨38, true, (101437/1000000)⟩⟩, ⟨.polynomial 38, [76], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 39, [25], ⟨13, true, (35581/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (35581/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (101437/1000000)⟩, ⟨469, true, (59717/200000)⟩, ⟨347, false, (138821/250000)⟩, ⟨347, true, (144173/500000)⟩, ⟨359, true, (406823/1000000)⟩, ⟨259, true, (170333/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [50, 72, 82, 15, 91, 49], ⟨37, false, (156311/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [51, 73, 83, 16, 31, 46], ⟨78, false, (623851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 74, 84, 17, 83, 10], ⟨578, true, (141001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 22, 85, 32, 83, 28, 59], ⟨179, true, (47063/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 61, 83, 24, 95, 82, 81], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [50, 2, 15, 87, 92, 7], ⟨37, true, (224837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [51, 3, 16, 88, 54, 40], ⟨378, false, (192719/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [52, 4, 17, 89, 52], ⟨578, false, (120193/250000)⟩⟩]
def state5 : List Endpoint := [⟨578, false, (120193/250000)⟩, ⟨378, false, (192719/500000)⟩, ⟨37, true, (224837/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨179, true, (47063/500000)⟩, ⟨578, true, (141001/1000000)⟩, ⟨78, false, (623851/1000000)⟩, ⟨37, false, (156311/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 62, 87, 26, 93, 69, 68], ⟨456, true, (120727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 67, 32, 31, 16, 68, 65], ⟨579, true, (59639/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [52, 67, 80, 84, 82, 71, 7], ⟨567, true, (99763/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [50, 1, 27, 83, 85, 2, 14], ⟨467, true, (62043/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [49, 70, 26, 17, 79, 36], ⟨479, true, (26511/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 71, 27, 18, 19, 72, 69], ⟨579, true, (63149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [18, 2, 79, 82, 42, 87, 30], ⟨269, true, (214471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [19, 3, 80, 83, 84, 29], ⟨136, true, (2261/15625)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (2261/15625)⟩, ⟨269, true, (214471/1000000)⟩, ⟨579, true, (63149/500000)⟩, ⟨479, true, (26511/250000)⟩, ⟨467, true, (62043/500000)⟩, ⟨567, true, (99763/1000000)⟩, ⟨579, true, (59639/500000)⟩, ⟨456, true, (120727/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [20, 4, 81, 84, 83, 37], ⟨369, true, (17809/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [53, 20, 0, 85, 53], ⟨469, false, (144931/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [54, 5, 39, 23, 18, 102, 98], ⟨17, true, (135163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 6, 40, 24, 20, 94, 90], ⟨127, true, (109223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [56, 7, 41, 25, 56], ⟨347, false, (552479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 7, 42, 40, 112, 33, 110], ⟨27, true, (136107/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [15, 76, 86, 87, 109, 104, 103], ⟨56, true, (2921/8000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [16, 77, 87, 88, 17, 33], ⟨67, true, (127291/1000000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (127291/1000000)⟩, ⟨56, true, (2921/8000)⟩, ⟨27, true, (136107/1000000)⟩, ⟨347, false, (552479/1000000)⟩, ⟨127, true, (109223/500000)⟩, ⟨17, true, (135163/1000000)⟩, ⟨469, false, (144931/250000)⟩, ⟨369, true, (17809/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (127291/1000000)⟩, ⟨56, true, (2921/8000)⟩, ⟨27, true, (136107/1000000)⟩, ⟨347, false, (552479/1000000)⟩, ⟨127, true, (109223/500000)⟩, ⟨17, true, (135163/1000000)⟩, ⟨469, false, (144931/250000)⟩, ⟨369, true, (17809/125000)⟩, ⟨136, true, (2261/15625)⟩, ⟨269, true, (214471/1000000)⟩, ⟨579, true, (63149/500000)⟩, ⟨479, true, (26511/250000)⟩, ⟨467, true, (62043/500000)⟩, ⟨567, true, (99763/1000000)⟩, ⟨456, true, (120727/1000000)⟩, ⟨578, false, (120193/250000)⟩, ⟨378, false, (192719/500000)⟩, ⟨236, true, (28993/250000)⟩, ⟨179, true, (47063/500000)⟩, ⟨78, false, (623851/1000000)⟩, ⟨37, false, (156311/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (101437/1000000)⟩, ⟨89, true, (13061/40000)⟩, ⟨79, true, (3401/31250)⟩, ⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (53330403339/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 26, 33, 41, 48, 49, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [16, 48, 57, 58, 77, 24, 23], ⟨69, true, (23349/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [17, 49, 58, 59, 31, 16], ⟨568, false, (170249/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 49, 13, 14, 64, 10, 28], ⟨137, true, (205841/1000000)⟩⟩, ⟨.polynomial 40, [5, 77, 68], ⟨25, true, (322107/1000000)⟩⟩, ⟨.polynomial 41, [79, 9, 55], ⟨14, true, (321163/1000000)⟩⟩, ⟨.polynomial 42, [80, 29, 16], ⟨49, true, (76969/250000)⟩⟩, ⟨.polynomial 43, [6, 77, 54], ⟨78, true, (313291/1000000)⟩⟩, ⟨.polynomial 0, [78, 6, 53], ⟨89, true, (46599/125000)⟩⟩]
def state8 : List Endpoint := [⟨89, true, (46599/125000)⟩, ⟨78, true, (313291/1000000)⟩, ⟨49, true, (76969/250000)⟩, ⟨14, true, (321163/1000000)⟩, ⟨25, true, (322107/1000000)⟩, ⟨137, true, (205841/1000000)⟩, ⟨568, false, (170249/500000)⟩, ⟨69, true, (23349/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [25, 75, 69], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 45, [72, 18, 55], ⟨289, true, (400471/1000000)⟩⟩, ⟨.polynomial 46, [71, 68, 22], ⟨347, true, (155043/500000)⟩⟩, ⟨.polynomial 47, [68, 18, 57], ⟨389, true, (41059/125000)⟩⟩, ⟨.polynomial 48, [25, 22, 59], ⟨569, true, (319061/1000000)⟩⟩, ⟨.polynomial 1, [94, 86, 9, 35, 56], ⟨28, true, (55457/500000)⟩⟩, ⟨.polynomial 2, [92, 7, 36, 88, 53], ⟨37, true, (23231/100000)⟩⟩, ⟨.polynomial 49, [6, 41, 36, 75, 48], ⟨239, true, (256607/1000000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (256607/1000000)⟩, ⟨37, true, (23231/100000)⟩, ⟨28, true, (55457/500000)⟩, ⟨569, true, (319061/1000000)⟩, ⟨389, true, (41059/125000)⟩, ⟨347, true, (155043/500000)⟩, ⟨289, true, (400471/1000000)⟩, ⟨234, true, (75493/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [78, 74, 77, 13, 19], ⟨136, true, (9467/62500)⟩⟩, ⟨.polynomial 5, [6, 42, 77, 68, 50], ⟨479, true, (108487/1000000)⟩⟩, ⟨.polynomial 8, [98, 80, 13, 39, 55], ⟨13, true, (175867/1000000)⟩⟩, ⟨.polynomial 51, [0, 68, 91, 78, 59], ⟨139, true, (112121/1000000)⟩⟩, ⟨.polynomial 52, [79, 71, 17, 75, 53], ⟨157, true, (9477/100000)⟩⟩, ⟨.polynomial 53, [22, 67, 92, 8, 19], ⟨69, true, (186871/1000000)⟩⟩, ⟨.polynomial 54, [7, 70, 15, 80, 38], ⟨67, true, (32911/250000)⟩⟩, ⟨.polynomial 11, [83, 72, 3, 75, 52], ⟨149, true, (49781/500000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (49781/500000)⟩, ⟨67, true, (32911/250000)⟩, ⟨69, true, (186871/1000000)⟩, ⟨157, true, (9477/100000)⟩, ⟨139, true, (112121/1000000)⟩, ⟨13, true, (175867/1000000)⟩, ⟨479, true, (108487/1000000)⟩, ⟨136, true, (9467/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [103, 88, 84, 104, 18, 45, 61], ⟨39, true, (217383/1000000)⟩⟩, ⟨.polynomial 56, [94, 8, 39, 46, 92, 84, 58], ⟨256, true, (134207/1000000)⟩⟩, ⟨.polynomial 17, [82, 2, 71, 88, 14, 77, 54], ⟨379, true, (163173/1000000)⟩⟩, ⟨.polynomial 18, [23, 77, 100, 94, 13, 41, 62], ⟨46, true, (66173/500000)⟩⟩, ⟨.polynomial 19, [19, 38, 88, 93, 12, 82, 64], ⟨357, true, (18047/125000)⟩⟩, ⟨.polynomial 21, [107, 77, 0, 100, 103, 86, 27], ⟨37, true, (117063/500000)⟩⟩, ⟨.polynomial 21, [108, 78, 1, 101, 104, 87, 50], ⟨568, true, (127501/1000000)⟩⟩, ⟨.polynomial 22, [110, 49, 26, 4, 12, 13, 64], ⟨79, true, (7991/62500)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (7991/62500)⟩, ⟨568, true, (127501/1000000)⟩, ⟨37, true, (117063/500000)⟩, ⟨357, true, (18047/125000)⟩, ⟨46, true, (66173/500000)⟩, ⟨379, true, (163173/1000000)⟩, ⟨256, true, (134207/1000000)⟩, ⟨39, true, (217383/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [23, 50, 100, 5, 53, 14, 65], ⟨279, true, (182351/1000000)⟩⟩, ⟨.polynomial 24, [29, 78, 98, 25, 107, 23, 60], ⟨27, true, (147861/1000000)⟩⟩, ⟨.polynomial 27, [0, 108, 99], ⟨25, true, (333861/1000000)⟩⟩, ⟨.polynomial 29, [12, 106, 83], ⟨78, true, (79411/250000)⟩⟩, ⟨.polynomial 30, [107, 14, 82], ⟨89, true, (372871/1000000)⟩⟩, ⟨.polynomial 31, [11, 100, 6], ⟨258, true, (88677/250000)⟩⟩, ⟨.polynomial 35, [70, 11, 20], ⟨347, false, (33971/62500)⟩⟩, ⟨.polynomial 57, [10, 12, 49], ⟨359, true, (433847/1000000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (433847/1000000)⟩, ⟨347, false, (33971/62500)⟩, ⟨258, true, (88677/250000)⟩, ⟨89, true, (372871/1000000)⟩, ⟨78, true, (79411/250000)⟩, ⟨25, true, (333861/1000000)⟩, ⟨27, true, (147861/1000000)⟩, ⟨279, true, (182351/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨359, true, (433847/1000000)⟩, ⟨347, false, (33971/62500)⟩, ⟨258, true, (88677/250000)⟩, ⟨89, true, (372871/1000000)⟩, ⟨78, true, (79411/250000)⟩, ⟨25, true, (333861/1000000)⟩, ⟨27, true, (147861/1000000)⟩, ⟨279, true, (182351/1000000)⟩, ⟨79, true, (7991/62500)⟩, ⟨37, true, (117063/500000)⟩, ⟨357, true, (18047/125000)⟩, ⟨46, true, (66173/500000)⟩, ⟨379, true, (163173/1000000)⟩, ⟨39, true, (217383/1000000)⟩, ⟨149, true, (49781/500000)⟩, ⟨67, true, (32911/250000)⟩, ⟨157, true, (9477/100000)⟩, ⟨139, true, (112121/1000000)⟩, ⟨13, true, (175867/1000000)⟩, ⟨479, true, (108487/1000000)⟩, ⟨239, true, (256607/1000000)⟩, ⟨28, true, (55457/500000)⟩, ⟨347, true, (155043/500000)⟩, ⟨234, true, (75493/250000)⟩, ⟨14, true, (321163/1000000)⟩, ⟨137, true, (205841/1000000)⟩, ⟨127, true, (109223/500000)⟩, ⟨579, true, (63149/500000)⟩, ⟨467, true, (62043/500000)⟩, ⟨78, false, (623851/1000000)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (53330403339/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 26, 29, 31, 35, 37, 44, 50, 52, 59, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [28, 19, 51], ⟨469, true, (325573/1000000)⟩⟩, ⟨.polynomial 37, [60, 30], ⟨38, true, (54429/500000)⟩⟩, ⟨.polynomial 38, [25], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [51, 71, 80, 9, 24, 46], ⟨78, false, (311403/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 72, 81, 10, 80, 6], ⟨578, true, (28547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 15, 82, 14, 80, 22, 58], ⟨179, true, (23757/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 60, 80, 17, 89, 29, 79], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [50, 2, 11, 84, 87, 5], ⟨37, true, (9447/40000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (9447/40000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨179, true, (23757/250000)⟩, ⟨578, true, (28547/200000)⟩, ⟨78, false, (311403/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (54429/500000)⟩, ⟨469, true, (325573/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [51, 3, 12, 85, 54, 42], ⟨378, false, (384023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [52, 4, 13, 86, 52], ⟨578, false, (465851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 62, 84, 25, 89, 68, 67], ⟨456, true, (60387/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [49, 38, 18, 79, 81, 0, 10], ⟨467, true, (2569/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [49, 67, 37, 34, 75, 26], ⟨479, true, (108859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 68, 38, 35, 13, 69, 66], ⟨579, true, (25833/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [15, 2, 75, 78, 11, 85, 40], ⟨126, true, (306861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [16, 3, 76, 79, 35, 84, 22], ⟨269, true, (64987/250000)⟩⟩]
def state14 : List Endpoint := [⟨269, true, (64987/250000)⟩, ⟨126, true, (306861/1000000)⟩, ⟨579, true, (25833/200000)⟩, ⟨479, true, (108859/1000000)⟩, ⟨467, true, (2569/20000)⟩, ⟨456, true, (60387/500000)⟩, ⟨578, false, (465851/1000000)⟩, ⟨378, false, (384023/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 4, 77, 80, 81, 41], ⟨136, true, (38491/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [18, 5, 78, 81, 80, 29], ⟨369, true, (146663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [54, 17, 0, 82, 54], ⟨469, false, (575533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 6, 31, 41, 37, 43, 94], ⟨17, true, (29947/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [56, 7, 32, 42, 56], ⟨347, false, (135791/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 37, 46, 31, 104, 26, 103], ⟨27, true, (29913/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [13, 74, 82, 83, 14, 26], ⟨67, true, (3353/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [14, 75, 83, 84, 36, 31, 26], ⟨69, true, (208873/1000000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (208873/1000000)⟩, ⟨67, true, (3353/25000)⟩, ⟨27, true, (29913/200000)⟩, ⟨347, false, (135791/250000)⟩, ⟨17, true, (29947/200000)⟩, ⟨469, false, (575533/1000000)⟩, ⟨369, true, (146663/1000000)⟩, ⟨136, true, (38491/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨69, true, (208873/1000000)⟩, ⟨67, true, (3353/25000)⟩, ⟨27, true, (29913/200000)⟩, ⟨347, false, (135791/250000)⟩, ⟨17, true, (29947/200000)⟩, ⟨469, false, (575533/1000000)⟩, ⟨369, true, (146663/1000000)⟩, ⟨136, true, (38491/250000)⟩, ⟨269, true, (64987/250000)⟩, ⟨126, true, (306861/1000000)⟩, ⟨579, true, (25833/200000)⟩, ⟨479, true, (108859/1000000)⟩, ⟨467, true, (2569/20000)⟩, ⟨456, true, (60387/500000)⟩, ⟨578, false, (465851/1000000)⟩, ⟨378, false, (384023/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨179, true, (23757/250000)⟩, ⟨78, false, (311403/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (54429/500000)⟩, ⟨79, true, (7991/62500)⟩, ⟨149, true, (49781/500000)⟩, ⟨139, true, (112121/1000000)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 32, 38, 41, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 45, 53, 54, 28, 14], ⟨568, false, (332287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 45, 12, 13, 59, 8, 24], ⟨137, true, (10703/50000)⟩⟩, ⟨.polynomial 40, [4, 71, 63], ⟨25, true, (67113/200000)⟩⟩, ⟨.polynomial 41, [73, 7, 51], ⟨14, true, (67147/200000)⟩⟩, ⟨.polynomial 42, [74, 25, 15], ⟨49, true, (65943/200000)⟩⟩, ⟨.polynomial 43, [6, 71, 50], ⟨78, true, (8003/25000)⟩⟩, ⟨.polynomial 0, [72, 6, 49], ⟨89, true, (394873/1000000)⟩⟩, ⟨.polynomial 44, [23, 69, 64], ⟨234, true, (304809/1000000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (304809/1000000)⟩, ⟨89, true, (394873/1000000)⟩, ⟨78, true, (8003/25000)⟩, ⟨49, true, (65943/200000)⟩, ⟨14, true, (67147/200000)⟩, ⟨25, true, (67113/200000)⟩, ⟨137, true, (10703/50000)⟩, ⟨568, false, (332287/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [67, 16, 51], ⟨289, true, (111487/250000)⟩⟩, ⟨.polynomial 46, [66, 63, 21], ⟨347, true, (6289/20000)⟩⟩, ⟨.polynomial 47, [63, 16, 53], ⟨389, true, (332663/1000000)⟩⟩, ⟨.polynomial 1, [86, 79, 8, 31, 51], ⟨28, true, (7207/62500)⟩⟩, ⟨.polynomial 2, [84, 6, 32, 81, 48], ⟨37, true, (118963/500000)⟩⟩, ⟨.polynomial 49, [5, 36, 32, 69, 43], ⟨239, true, (278089/1000000)⟩⟩, ⟨.polynomial 50, [72, 68, 71, 12, 17], ⟨136, true, (155477/1000000)⟩⟩, ⟨.polynomial 5, [5, 37, 71, 63, 45], ⟨479, true, (21871/200000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (21871/200000)⟩, ⟨136, true, (155477/1000000)⟩, ⟨239, true, (278089/1000000)⟩, ⟨37, true, (118963/500000)⟩, ⟨28, true, (7207/62500)⟩, ⟨389, true, (332663/1000000)⟩, ⟨347, true, (6289/20000)⟩, ⟨289, true, (111487/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [90, 74, 12, 35, 50], ⟨13, true, (23663/125000)⟩⟩, ⟨.polynomial 51, [0, 63, 84, 72, 54], ⟨139, true, (22803/200000)⟩⟩, ⟨.polynomial 54, [5, 63, 12, 72, 33], ⟨67, true, (135143/1000000)⟩⟩, ⟨.polynomial 11, [75, 65, 1, 68, 46], ⟨149, true, (24949/250000)⟩⟩, ⟨.polynomial 55, [93, 80, 76, 94, 15, 39, 54], ⟨39, true, (14561/62500)⟩⟩, ⟨.polynomial 58, [1, 37, 3, 83, 77, 30, 51], ⟨269, true, (134297/500000)⟩⟩, ⟨.polynomial 56, [86, 7, 35, 41, 84, 77, 52], ⟨256, true, (138181/1000000)⟩⟩, ⟨.polynomial 17, [75, 3, 65, 81, 12, 71, 49], ⟨379, true, (163777/1000000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (163777/1000000)⟩, ⟨256, true, (138181/1000000)⟩, ⟨269, true, (134297/500000)⟩, ⟨39, true, (14561/62500)⟩, ⟨149, true, (24949/250000)⟩, ⟨67, true, (135143/1000000)⟩, ⟨139, true, (22803/200000)⟩, ⟨13, true, (23663/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [21, 71, 92, 86, 12, 37, 56], ⟨46, true, (134539/1000000)⟩⟩, ⟨.polynomial 19, [17, 35, 81, 86, 11, 76, 58], ⟨357, true, (148061/1000000)⟩⟩, ⟨.polynomial 21, [98, 71, 0, 92, 95, 79, 25], ⟨37, true, (120471/500000)⟩⟩, ⟨.polynomial 21, [99, 72, 1, 93, 96, 80, 51], ⟨568, true, (128049/1000000)⟩⟩, ⟨.polynomial 22, [101, 45, 24, 4, 11, 12, 58], ⟨79, true, (66547/500000)⟩⟩, ⟨.polynomial 23, [21, 46, 92, 5, 48, 13, 59], ⟨279, true, (93269/500000)⟩⟩, ⟨.polynomial 24, [27, 72, 91, 23, 99, 21, 55], ⟨27, true, (158797/1000000)⟩⟩, ⟨.polynomial 27, [0, 100, 92], ⟨25, true, (344797/1000000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (344797/1000000)⟩, ⟨27, true, (158797/1000000)⟩, ⟨279, true, (93269/500000)⟩, ⟨79, true, (66547/500000)⟩, ⟨568, true, (128049/1000000)⟩, ⟨37, true, (120471/500000)⟩, ⟨357, true, (148061/1000000)⟩, ⟨46, true, (134539/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [13, 98, 77], ⟨78, true, (321143/1000000)⟩⟩, ⟨.polynomial 31, [10, 92, 5], ⟨258, true, (35923/100000)⟩⟩, ⟨.polynomial 59, [93, 12, 77], ⟨289, true, (227297/500000)⟩⟩, ⟨.polynomial 35, [64, 11, 19], ⟨347, false, (33879/62500)⟩⟩, ⟨.polynomial 57, [10, 12, 46], ⟨359, true, (441003/1000000)⟩⟩, ⟨.polynomial 36, [49, 21, 81], ⟨469, true, (66161/200000)⟩⟩, ⟨.polynomial 37, [90, 56], ⟨38, true, (109143/1000000)⟩⟩, ⟨.polynomial 38, [31], ⟨123, true, (304809/1000000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (304809/1000000)⟩, ⟨38, true, (109143/1000000)⟩, ⟨469, true, (66161/200000)⟩, ⟨359, true, (441003/1000000)⟩, ⟨347, false, (33879/62500)⟩, ⟨289, true, (227297/500000)⟩, ⟨258, true, (35923/100000)⟩, ⟨78, true, (321143/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨123, true, (304809/1000000)⟩, ⟨38, true, (109143/1000000)⟩, ⟨469, true, (66161/200000)⟩, ⟨359, true, (441003/1000000)⟩, ⟨347, false, (33879/62500)⟩, ⟨289, true, (227297/500000)⟩, ⟨258, true, (35923/100000)⟩, ⟨78, true, (321143/1000000)⟩, ⟨25, true, (344797/1000000)⟩, ⟨27, true, (158797/1000000)⟩, ⟨279, true, (93269/500000)⟩, ⟨79, true, (66547/500000)⟩, ⟨37, true, (120471/500000)⟩, ⟨357, true, (148061/1000000)⟩, ⟨46, true, (134539/1000000)⟩, ⟨379, true, (163777/1000000)⟩, ⟨39, true, (14561/62500)⟩, ⟨149, true, (24949/250000)⟩, ⟨67, true, (135143/1000000)⟩, ⟨139, true, (22803/200000)⟩, ⟨13, true, (23663/125000)⟩, ⟨239, true, (278089/1000000)⟩, ⟨28, true, (7207/62500)⟩, ⟨347, true, (6289/20000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨89, true, (394873/1000000)⟩, ⟨14, true, (67147/200000)⟩, ⟨137, true, (10703/50000)⟩, ⟨579, true, (25833/200000)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 26, 28, 30, 32, 33, 36, 38, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [46, 66, 74, 9, 22, 41], ⟨78, false, (9722/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [47, 67, 75, 10, 74, 7], ⟨578, true, (2867/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [47, 15, 76, 14, 74, 21, 53], ⟨179, true, (95229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 55, 74, 17, 83, 27, 73], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [45, 2, 11, 78, 48, 37], ⟨378, false, (383691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [46, 3, 12, 79, 46], ⟨578, false, (28897/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 56, 77, 24, 82, 62, 61], ⟨456, true, (151/1250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [43, 35, 17, 73, 74, 0, 9], ⟨467, true, (129257/1000000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (129257/1000000)⟩, ⟨456, true, (151/1250)⟩, ⟨578, false, (28897/62500)⟩, ⟨378, false, (383691/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨179, true, (95229/1000000)⟩, ⟨578, true, (2867/20000)⟩, ⟨78, false, (9722/15625)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [43, 61, 35, 31, 69, 25], ⟨479, true, (109439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 62, 36, 32, 12, 63, 60], ⟨579, true, (32481/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [14, 2, 69, 72, 73, 37], ⟨136, true, (9737/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [15, 3, 70, 73, 72, 26], ⟨369, true, (29433/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [46, 14, 0, 74, 46], ⟨469, false, (575031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [47, 4, 28, 36, 33, 39, 85], ⟨17, true, (30939/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [48, 5, 29, 37, 48], ⟨347, false, (27099/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 65, 73, 74, 27, 22], ⟨67, true, (136239/1000000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (136239/1000000)⟩, ⟨347, false, (27099/50000)⟩, ⟨17, true, (30939/200000)⟩, ⟨469, false, (575031/1000000)⟩, ⟨369, true, (29433/200000)⟩, ⟨136, true, (9737/62500)⟩, ⟨579, true, (32481/250000)⟩, ⟨479, true, (109439/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [11, 66, 74, 75, 32, 27, 41], ⟨69, true, (110377/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [12, 67, 75, 76, 38, 27, 22], ⟨269, true, (2737/10000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 68, 76, 77, 51, 12], ⟨568, false, (330369/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 68, 10, 11, 82, 8, 38], ⟨137, true, (215767/1000000)⟩⟩, ⟨.polynomial 41, [95, 6, 73], ⟨14, true, (68139/200000)⟩⟩, ⟨.polynomial 42, [96, 32, 12], ⟨49, true, (335533/1000000)⟩⟩, ⟨.polynomial 43, [6, 93, 72], ⟨78, true, (322239/1000000)⟩⟩, ⟨.polynomial 0, [94, 6, 71], ⟨89, true, (203377/500000)⟩⟩]
def state23 : List Endpoint := [⟨89, true, (203377/500000)⟩, ⟨78, true, (322239/1000000)⟩, ⟨49, true, (335533/1000000)⟩, ⟨14, true, (68139/200000)⟩, ⟨137, true, (215767/1000000)⟩, ⟨568, false, (330369/1000000)⟩, ⟨269, true, (2737/10000)⟩, ⟨69, true, (110377/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [20, 91, 86], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 45, [89, 7, 73], ⟨289, true, (4597/10000)⟩⟩, ⟨.polynomial 46, [88, 85, 18], ⟨347, true, (315257/1000000)⟩⟩, ⟨.polynomial 47, [85, 15, 75], ⟨389, true, (66633/200000)⟩⟩, ⟨.polynomial 1, [108, 101, 36, 29, 73], ⟨28, true, (116571/1000000)⟩⟩, ⟨.polynomial 49, [4, 48, 29, 90, 64], ⟨239, true, (3513/12500)⟩⟩, ⟨.polynomial 50, [93, 89, 92, 10, 15], ⟨136, true, (156109/1000000)⟩⟩, ⟨.polynomial 5, [4, 48, 92, 84, 66], ⟨479, true, (109531/1000000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (109531/1000000)⟩, ⟨136, true, (156109/1000000)⟩, ⟨239, true, (3513/12500)⟩, ⟨28, true, (116571/1000000)⟩, ⟨389, true, (66633/200000)⟩, ⟨347, true, (315257/1000000)⟩, ⟨289, true, (4597/10000)⟩, ⟨234, true, (7629/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨479, true, (109531/1000000)⟩, ⟨136, true, (156109/1000000)⟩, ⟨239, true, (3513/12500)⟩, ⟨28, true, (116571/1000000)⟩, ⟨389, true, (66633/200000)⟩, ⟨347, true, (315257/1000000)⟩, ⟨289, true, (4597/10000)⟩, ⟨234, true, (7629/25000)⟩, ⟨89, true, (203377/500000)⟩, ⟨78, true, (322239/1000000)⟩, ⟨49, true, (335533/1000000)⟩, ⟨14, true, (68139/200000)⟩, ⟨137, true, (215767/1000000)⟩, ⟨568, false, (330369/1000000)⟩, ⟨579, true, (32481/250000)⟩, ⟨467, true, (129257/1000000)⟩, ⟨456, true, (151/1250)⟩, ⟨378, false, (383691/1000000)⟩, ⟨179, true, (95229/1000000)⟩, ⟨78, false, (9722/15625)⟩, ⟨123, true, (304809/1000000)⟩, ⟨25, true, (344797/1000000)⟩, ⟨37, true, (120471/500000)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 24, 25, 27, 29, 31, 32, 40, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 8, [73, 57, 11, 20, 33], ⟨13, true, (48029/250000)⟩⟩, ⟨.polynomial 51, [0, 46, 67, 55, 37], ⟨139, true, (114411/1000000)⟩⟩, ⟨.polynomial 54, [24, 46, 11, 55, 19], ⟨67, true, (27301/200000)⟩⟩, ⟨.polynomial 11, [58, 48, 1, 51, 29], ⟨149, true, (19969/200000)⟩⟩, ⟨.polynomial 55, [76, 63, 59, 77, 14, 24, 37], ⟨39, true, (118033/500000)⟩⟩, ⟨.polynomial 56, [68, 6, 21, 25, 66, 59, 34], ⟨256, true, (138707/1000000)⟩⟩, ⟨.polynomial 60, [15, 2, 47, 17, 14, 53, 31], ⟨79, true, (33761/250000)⟩⟩, ⟨.polynomial 17, [58, 3, 48, 64, 11, 54, 32], ⟨379, true, (163857/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (163857/1000000)⟩, ⟨79, true, (33761/250000)⟩, ⟨256, true, (138707/1000000)⟩, ⟨39, true, (118033/500000)⟩, ⟨149, true, (19969/200000)⟩, ⟨67, true, (27301/200000)⟩, ⟨139, true, (114411/1000000)⟩, ⟨13, true, (48029/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 18, [29, 54, 75, 69, 11, 24, 39], ⟨46, true, (135783/1000000)⟩⟩, ⟨.polynomial 19, [16, 23, 64, 69, 11, 59, 41], ⟨357, true, (14869/100000)⟩⟩, ⟨.polynomial 21, [81, 54, 0, 75, 78, 62, 23], ⟨37, true, (121259/500000)⟩⟩, ⟨.polynomial 21, [82, 55, 1, 76, 79, 63, 34], ⟨568, true, (128143/1000000)⟩⟩, ⟨.polynomial 23, [19, 30, 74, 4, 32, 12, 41], ⟨279, true, (93559/500000)⟩⟩, ⟨.polynomial 24, [34, 54, 73, 21, 81, 19, 37], ⟨27, true, (10219/62500)⟩⟩, ⟨.polynomial 27, [0, 82, 74], ⟨25, true, (5461/15625)⟩⟩, ⟨.polynomial 29, [12, 80, 59], ⟨78, true, (64501/200000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (64501/200000)⟩, ⟨25, true, (5461/15625)⟩, ⟨27, true, (10219/62500)⟩, ⟨279, true, (93559/500000)⟩, ⟨568, true, (128143/1000000)⟩, ⟨37, true, (121259/500000)⟩, ⟨357, true, (14869/100000)⟩, ⟨46, true, (135783/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [10, 74, 4], ⟨258, true, (7197/20000)⟩⟩, ⟨.polynomial 35, [45, 9, 17], ⟨347, false, (33863/62500)⟩⟩, ⟨.polynomial 57, [8, 10, 32], ⟨359, true, (442471/1000000)⟩⟩, ⟨.polynomial 36, [34, 19, 62], ⟨469, true, (82947/250000)⟩⟩, ⟨.polynomial 37, [71, 39], ⟨38, true, (54653/500000)⟩⟩, ⟨.polynomial 38, [28], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 82, 90, 8, 25, 57], ⟨78, false, (155509/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 83, 91, 9, 90, 6], ⟨578, true, (28687/200000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (28687/200000)⟩, ⟨78, false, (155509/250000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (54653/500000)⟩, ⟨469, true, (82947/250000)⟩, ⟨359, true, (442471/1000000)⟩, ⟨347, false, (33863/62500)⟩, ⟨258, true, (7197/20000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 14, 92, 13, 90, 22, 69], ⟨179, true, (95271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [62, 71, 90, 16, 99, 32, 89], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 2, 10, 94, 64, 53], ⟨378, false, (191781/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [62, 3, 11, 95, 62], ⟨578, false, (46099/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 72, 93, 25, 98, 78, 77], ⟨456, true, (15101/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [59, 43, 16, 89, 90, 0, 9], ⟨467, true, (64701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [59, 77, 42, 35, 85, 26], ⟨479, true, (27387/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 78, 43, 36, 12, 79, 76], ⟨579, true, (813/6250)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (813/6250)⟩, ⟨479, true, (27387/250000)⟩, ⟨467, true, (64701/500000)⟩, ⟨456, true, (15101/125000)⟩, ⟨578, false, (46099/100000)⟩, ⟨378, false, (191781/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨179, true, (95271/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [14, 2, 85, 88, 89, 44], ⟨136, true, (156159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [15, 3, 86, 89, 88, 25], ⟨369, true, (147249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [62, 14, 0, 90, 62], ⟨469, false, (574947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 4, 27, 40, 34, 46, 101], ⟨17, true, (78053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [64, 5, 28, 41, 64], ⟨347, false, (541791/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 81, 89, 90, 26, 21], ⟨67, true, (136997/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [11, 82, 90, 91, 33, 31, 46], ⟨69, true, (112709/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [12, 83, 91, 92, 41, 26, 45], ⟨269, true, (137991/500000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (137991/500000)⟩, ⟨69, true, (112709/500000)⟩, ⟨67, true, (136997/1000000)⟩, ⟨347, false, (541791/1000000)⟩, ⟨17, true, (78053/500000)⟩, ⟨469, false, (574947/1000000)⟩, ⟨369, true, (147249/1000000)⟩, ⟨136, true, (156159/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨269, true, (137991/500000)⟩, ⟨69, true, (112709/500000)⟩, ⟨67, true, (136997/1000000)⟩, ⟨347, false, (541791/1000000)⟩, ⟨17, true, (78053/500000)⟩, ⟨469, false, (574947/1000000)⟩, ⟨369, true, (147249/1000000)⟩, ⟨136, true, (156159/1000000)⟩, ⟨579, true, (813/6250)⟩, ⟨479, true, (27387/250000)⟩, ⟨467, true, (64701/500000)⟩, ⟨456, true, (15101/125000)⟩, ⟨578, false, (46099/100000)⟩, ⟨378, false, (191781/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨179, true, (95271/1000000)⟩, ⟨78, false, (155509/250000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (54653/500000)⟩, ⟨25, true, (5461/15625)⟩, ⟨37, true, (121259/500000)⟩, ⟨79, true, (33761/250000)⟩, ⟨149, true, (19969/200000)⟩, ⟨139, true, (114411/1000000)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 25, 29, 33, 36, 38, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 45, 53, 54, 28, 12], ⟨568, false, (329623/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 45, 10, 11, 59, 8, 24], ⟨137, true, (54029/250000)⟩⟩, ⟨.polynomial 41, [72, 6, 50], ⟨14, true, (171053/500000)⟩⟩, ⟨.polynomial 42, [73, 24, 12], ⟨49, true, (42199/125000)⟩⟩, ⟨.polynomial 43, [6, 70, 49], ⟨78, true, (322997/1000000)⟩⟩, ⟨.polynomial 0, [71, 6, 48], ⟨89, true, (205709/500000)⟩⟩, ⟨.polynomial 44, [20, 68, 63], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 45, [66, 7, 50], ⟨289, true, (230991/500000)⟩⟩]
def state30 : List Endpoint := [⟨289, true, (230991/500000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨89, true, (205709/500000)⟩, ⟨78, true, (322997/1000000)⟩, ⟨49, true, (42199/125000)⟩, ⟨14, true, (171053/500000)⟩, ⟨137, true, (54029/250000)⟩, ⟨568, false, (329623/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [65, 62, 18], ⟨347, true, (157701/500000)⟩⟩, ⟨.polynomial 47, [62, 15, 52], ⟨389, true, (333249/1000000)⟩⟩, ⟨.polynomial 1, [85, 78, 29, 28, 50], ⟨28, true, (58611/500000)⟩⟩, ⟨.polynomial 49, [4, 34, 28, 67, 41], ⟨239, true, (281461/1000000)⟩⟩, ⟨.polynomial 50, [70, 66, 69, 10, 15], ⟨136, true, (2441/15625)⟩⟩, ⟨.polynomial 5, [4, 35, 69, 61, 43], ⟨479, true, (21913/200000)⟩⟩, ⟨.polynomial 8, [88, 72, 11, 31, 48], ⟨13, true, (24093/125000)⟩⟩, ⟨.polynomial 51, [0, 61, 82, 70, 52], ⟨139, true, (114499/1000000)⟩⟩]
def state31 : List Endpoint := [⟨139, true, (114499/1000000)⟩, ⟨13, true, (24093/125000)⟩, ⟨479, true, (21913/200000)⟩, ⟨136, true, (2441/15625)⟩, ⟨239, true, (281461/1000000)⟩, ⟨28, true, (58611/500000)⟩, ⟨389, true, (333249/1000000)⟩, ⟨347, true, (157701/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [36, 61, 11, 70, 29], ⟨67, true, (137117/1000000)⟩⟩, ⟨.polynomial 11, [73, 63, 1, 66, 44], ⟨149, true, (6241/62500)⟩⟩, ⟨.polynomial 55, [91, 78, 74, 92, 14, 35, 52], ⟨39, true, (236917/1000000)⟩⟩, ⟨.polynomial 56, [83, 6, 30, 36, 81, 74, 49], ⟨256, true, (6939/50000)⟩⟩, ⟨.polynomial 60, [15, 2, 62, 17, 14, 68, 46], ⟨79, true, (135899/1000000)⟩⟩, ⟨.polynomial 17, [73, 3, 63, 79, 11, 69, 47], ⟨379, true, (5121/31250)⟩⟩, ⟨.polynomial 18, [41, 69, 90, 84, 11, 33, 54], ⟨46, true, (136417/1000000)⟩⟩, ⟨.polynomial 19, [16, 31, 79, 84, 11, 74, 56], ⟨357, true, (29759/200000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (29759/200000)⟩, ⟨46, true, (136417/1000000)⟩, ⟨379, true, (5121/31250)⟩, ⟨79, true, (135899/1000000)⟩, ⟨256, true, (6939/50000)⟩, ⟨39, true, (236917/1000000)⟩, ⟨149, true, (6241/62500)⟩, ⟨67, true, (137117/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 21, [96, 69, 0, 90, 93, 77, 23], ⟨37, true, (243097/1000000)⟩⟩, ⟨.polynomial 21, [97, 70, 1, 91, 94, 78, 49], ⟨568, true, (64079/500000)⟩⟩, ⟨.polynomial 23, [19, 41, 89, 4, 43, 12, 56], ⟨279, true, (46801/250000)⟩⟩, ⟨.polynomial 24, [46, 69, 88, 21, 96, 19, 52], ⟨27, true, (165077/1000000)⟩⟩, ⟨.polynomial 27, [0, 97, 89], ⟨25, true, (351077/1000000)⟩⟩, ⟨.polynomial 29, [12, 95, 74], ⟨78, true, (323117/1000000)⟩⟩, ⟨.polynomial 31, [10, 89, 4], ⟨258, true, (179969/500000)⟩⟩, ⟨.polynomial 35, [60, 9, 17], ⟨347, false, (541759/1000000)⟩⟩]
def state33 : List Endpoint := [⟨347, false, (541759/1000000)⟩, ⟨258, true, (179969/500000)⟩, ⟨78, true, (323117/1000000)⟩, ⟨25, true, (351077/1000000)⟩, ⟨27, true, (165077/1000000)⟩, ⟨279, true, (46801/250000)⟩, ⟨568, true, (64079/500000)⟩, ⟨37, true, (243097/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [8, 10, 40], ⟨359, true, (442747/1000000)⟩⟩, ⟨.polynomial 36, [43, 19, 77], ⟨469, true, (331967/1000000)⟩⟩, ⟨.polynomial 37, [86, 50], ⟨38, true, (109353/1000000)⟩⟩, ⟨.polynomial 38, [28], ⟨123, true, (305203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [77, 97, 105, 8, 25, 72], ⟨78, false, (155487/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [78, 98, 106, 9, 105, 6], ⟨578, true, (143447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 14, 107, 13, 105, 22, 84], ⟨179, true, (95281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [77, 86, 105, 16, 114, 32, 104], ⟨236, true, (14901/125000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (14901/125000)⟩, ⟨179, true, (95281/1000000)⟩, ⟨578, true, (143447/1000000)⟩, ⟨78, false, (155487/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨38, true, (109353/1000000)⟩, ⟨469, true, (331967/1000000)⟩, ⟨359, true, (442747/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨236, true, (14901/125000)⟩, ⟨179, true, (95281/1000000)⟩, ⟨578, true, (143447/1000000)⟩, ⟨78, false, (155487/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨38, true, (109353/1000000)⟩, ⟨469, true, (331967/1000000)⟩, ⟨359, true, (442747/1000000)⟩, ⟨347, false, (541759/1000000)⟩, ⟨78, true, (323117/1000000)⟩, ⟨25, true, (351077/1000000)⟩, ⟨279, true, (46801/250000)⟩, ⟨37, true, (243097/1000000)⟩, ⟨379, true, (5121/31250)⟩, ⟨79, true, (135899/1000000)⟩, ⟨39, true, (236917/1000000)⟩, ⟨149, true, (6241/62500)⟩, ⟨67, true, (137117/1000000)⟩, ⟨139, true, (114499/1000000)⟩, ⟨13, true, (24093/125000)⟩, ⟨239, true, (281461/1000000)⟩, ⟨347, true, (157701/500000)⟩, ⟨289, true, (230991/500000)⟩, ⟨89, true, (205709/500000)⟩, ⟨14, true, (171053/500000)⟩, ⟨137, true, (54029/250000)⟩, ⟨579, true, (813/6250)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 18, 19, 21, 22, 23, 24, 25, 28, 31, 32, 34, 37, 38, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [39, 2, 9, 72, 42, 31], ⟨378, false, (23969/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [40, 3, 10, 73, 40], ⟨578, false, (230189/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 50, 71, 19, 76, 56, 55], ⟨456, true, (30203/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [37, 29, 14, 67, 68, 0, 9], ⟨467, true, (32357/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [37, 55, 29, 25, 63, 20], ⟨479, true, (109569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 56, 30, 26, 12, 57, 54], ⟨579, true, (130109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [14, 2, 63, 66, 67, 31], ⟨136, true, (156233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [15, 3, 64, 67, 66, 20], ⟨369, true, (2301/15625)⟩⟩]
def state35 : List Endpoint := [⟨369, true, (2301/15625)⟩, ⟨136, true, (156233/1000000)⟩, ⟨579, true, (130109/1000000)⟩, ⟨479, true, (109569/1000000)⟩, ⟨467, true, (32357/250000)⟩, ⟨456, true, (30203/250000)⟩, ⟨578, false, (230189/500000)⟩, ⟨378, false, (23969/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [40, 14, 0, 68, 40], ⟨469, false, (143733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 4, 22, 30, 28, 33, 79], ⟨17, true, (78241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [42, 5, 23, 31, 42], ⟨347, false, (108351/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 59, 67, 68, 23, 20], ⟨67, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [11, 60, 68, 69, 27, 26, 35], ⟨69, true, (227209/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [12, 61, 69, 70, 33, 24, 35], ⟨269, true, (55339/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 62, 70, 71, 45, 12], ⟨568, false, (41161/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 62, 10, 11, 76, 8, 33], ⟨137, true, (216191/1000000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (216191/1000000)⟩, ⟨568, false, (41161/125000)⟩, ⟨269, true, (55339/200000)⟩, ⟨69, true, (227209/1000000)⟩, ⟨67, true, (137307/1000000)⟩, ⟨347, false, (108351/200000)⟩, ⟨17, true, (78241/500000)⟩, ⟨469, false, (143733/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [89, 6, 67], ⟨14, true, (171241/500000)⟩⟩, ⟨.polynomial 42, [90, 31, 12], ⟨49, true, (84617/250000)⟩⟩, ⟨.polynomial 43, [6, 87, 66], ⟨78, true, (323307/1000000)⟩⟩, ⟨.polynomial 0, [88, 6, 65], ⟨89, true, (413209/1000000)⟩⟩, ⟨.polynomial 44, [20, 85, 80], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 45, [83, 7, 67], ⟨289, true, (92539/200000)⟩⟩, ⟨.polynomial 46, [82, 79, 18], ⟨347, true, (78857/250000)⟩⟩, ⟨.polynomial 47, [79, 15, 69], ⟨389, true, (20829/62500)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (20829/62500)⟩, ⟨347, true, (78857/250000)⟩, ⟨289, true, (92539/200000)⟩, ⟨234, true, (38151/125000)⟩, ⟨89, true, (413209/1000000)⟩, ⟨78, true, (323307/1000000)⟩, ⟨49, true, (84617/250000)⟩, ⟨14, true, (171241/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 1, [102, 95, 34, 29, 67], ⟨28, true, (117437/1000000)⟩⟩, ⟨.polynomial 49, [4, 43, 29, 84, 58], ⟨239, true, (281527/1000000)⟩⟩, ⟨.polynomial 50, [87, 83, 86, 10, 15], ⟨136, true, (156247/1000000)⟩⟩, ⟨.polynomial 5, [4, 43, 86, 78, 60], ⟨479, true, (27393/250000)⟩⟩, ⟨.polynomial 8, [105, 89, 11, 32, 65], ⟨13, true, (192891/1000000)⟩⟩, ⟨.polynomial 51, [0, 78, 99, 87, 69], ⟨139, true, (2863/25000)⟩⟩, ⟨.polynomial 54, [42, 78, 11, 87, 29], ⟨67, true, (137353/1000000)⟩⟩, ⟨.polynomial 11, [90, 80, 1, 83, 61], ⟨149, true, (49929/500000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (49929/500000)⟩, ⟨67, true, (137353/1000000)⟩, ⟨139, true, (2863/25000)⟩, ⟨13, true, (192891/1000000)⟩, ⟨479, true, (27393/250000)⟩, ⟨136, true, (156247/1000000)⟩, ⟨239, true, (281527/1000000)⟩, ⟨28, true, (117437/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨149, true, (49929/500000)⟩, ⟨67, true, (137353/1000000)⟩, ⟨139, true, (2863/25000)⟩, ⟨13, true, (192891/1000000)⟩, ⟨479, true, (27393/250000)⟩, ⟨136, true, (156247/1000000)⟩, ⟨239, true, (281527/1000000)⟩, ⟨28, true, (117437/1000000)⟩, ⟨389, true, (20829/62500)⟩, ⟨347, true, (78857/250000)⟩, ⟨289, true, (92539/200000)⟩, ⟨234, true, (38151/125000)⟩, ⟨89, true, (413209/1000000)⟩, ⟨78, true, (323307/1000000)⟩, ⟨49, true, (84617/250000)⟩, ⟨14, true, (171241/500000)⟩, ⟨137, true, (216191/1000000)⟩, ⟨568, false, (41161/125000)⟩, ⟨579, true, (130109/1000000)⟩, ⟨467, true, (32357/250000)⟩, ⟨456, true, (30203/250000)⟩, ⟨179, true, (95281/1000000)⟩, ⟨78, false, (155487/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨25, true, (351077/1000000)⟩, ⟨37, false, (156311/250000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨34, true, (108214805383579/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 28, 29, 33, 35, 36, 42, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 55, [74, 61, 57, 75, 14, 23, 35], ⟨39, true, (237239/1000000)⟩⟩, ⟨.polynomial 56, [66, 6, 21, 24, 64, 57, 32], ⟨256, true, (17349/125000)⟩⟩, ⟨.polynomial 60, [15, 2, 45, 17, 14, 51, 29], ⟨79, true, (136209/1000000)⟩⟩, ⟨.polynomial 17, [56, 3, 46, 62, 11, 52, 30], ⟨379, true, (1311/8000)⟩⟩, ⟨.polynomial 18, [28, 52, 73, 67, 11, 24, 37], ⟨46, true, (136629/1000000)⟩⟩, ⟨.polynomial 19, [16, 23, 62, 67, 11, 57, 39], ⟨357, true, (148813/1000000)⟩⟩, ⟨.polynomial 21, [79, 52, 0, 73, 76, 60, 23], ⟨37, true, (243349/1000000)⟩⟩, ⟨.polynomial 21, [80, 53, 1, 74, 77, 61, 32], ⟨568, true, (128161/1000000)⟩⟩]
def state39 : List Endpoint := [⟨568, true, (128161/1000000)⟩, ⟨37, true, (243349/1000000)⟩, ⟨357, true, (148813/1000000)⟩, ⟨46, true, (136629/1000000)⟩, ⟨379, true, (1311/8000)⟩, ⟨79, true, (136209/1000000)⟩, ⟨256, true, (17349/125000)⟩, ⟨39, true, (237239/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [19, 29, 72, 4, 31, 12, 39], ⟨279, true, (93609/500000)⟩⟩, ⟨.polynomial 24, [33, 52, 71, 21, 79, 19, 35], ⟨27, true, (165627/1000000)⟩⟩, ⟨.polynomial 27, [0, 80, 72], ⟨25, true, (351627/1000000)⟩⟩, ⟨.polynomial 29, [12, 78, 57], ⟨78, true, (323353/1000000)⟩⟩, ⟨.polynomial 31, [10, 72, 4], ⟨258, true, (359953/1000000)⟩⟩, ⟨.polynomial 35, [43, 9, 17], ⟨347, false, (541749/1000000)⟩⟩, ⟨.polynomial 57, [8, 10, 32], ⟨359, true, (442797/1000000)⟩⟩, ⟨.polynomial 36, [34, 19, 60], ⟨469, true, (83/250)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (83/250)⟩, ⟨359, true, (442797/1000000)⟩, ⟨347, false, (541749/1000000)⟩, ⟨258, true, (359953/1000000)⟩, ⟨78, true, (323353/1000000)⟩, ⟨25, true, (351627/1000000)⟩, ⟨27, true, (165627/1000000)⟩, ⟨279, true, (93609/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [69, 38], ⟨38, true, (109377/1000000)⟩⟩, ⟨.polynomial 38, [28], ⟨123, true, (38151/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [60, 80, 88, 8, 25, 55], ⟨78, false, (310959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [61, 81, 89, 9, 88, 6], ⟨578, true, (143449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 14, 90, 13, 88, 22, 67], ⟨179, true, (95283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [60, 69, 88, 16, 97, 32, 87], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [59, 2, 10, 92, 62, 51], ⟨378, false, (383481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 69, 90, 24, 95, 75, 74], ⟨456, true, (120813/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (120813/1000000)⟩, ⟨378, false, (383481/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (95283/1000000)⟩, ⟨578, true, (143449/1000000)⟩, ⟨78, false, (310959/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨38, true, (109377/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨456, true, (120813/1000000)⟩, ⟨378, false, (383481/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (95283/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨38, true, (109377/1000000)⟩, ⟨469, true, (83/250)⟩, ⟨359, true, (442797/1000000)⟩, ⟨347, false, (541749/1000000)⟩, ⟨78, true, (323353/1000000)⟩, ⟨25, true, (351627/1000000)⟩, ⟨279, true, (93609/500000)⟩, ⟨37, true, (243349/1000000)⟩, ⟨379, true, (1311/8000)⟩, ⟨79, true, (136209/1000000)⟩, ⟨39, true, (237239/1000000)⟩, ⟨149, true, (49929/500000)⟩, ⟨139, true, (2863/25000)⟩, ⟨13, true, (192891/1000000)⟩, ⟨479, true, (27393/250000)⟩, ⟨239, true, (281527/1000000)⟩, ⟨347, true, (78857/250000)⟩, ⟨289, true, (92539/200000)⟩, ⟨89, true, (413209/1000000)⟩, ⟨14, true, (171241/500000)⟩, ⟨137, true, (216191/1000000)⟩, ⟨579, true, (130109/1000000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 13, 15, 17, 20, 21, 23, 24, 26, 27, 28, 30, 33, 34, 36, 39, 40, 42, 50, 52, 54, 55, 56, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 100] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [31, 26, 11, 56, 57, 0, 6], ⟨467, true, (129433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 45, 26, 22, 8, 46, 44], ⟨579, true, (26023/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [10, 1, 52, 55, 56, 27], ⟨136, true, (156249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 2, 53, 56, 55, 16], ⟨369, true, (36817/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [33, 10, 0, 57, 33], ⟨469, false, (35933/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 24, 18, 26, 23, 29, 65], ⟨17, true, (78289/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [7, 48, 55, 56, 18, 15], ⟨67, true, (137433/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [8, 49, 56, 57, 22, 21, 30], ⟨69, true, (227887/1000000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (227887/1000000)⟩, ⟨67, true, (137433/1000000)⟩, ⟨17, true, (78289/500000)⟩, ⟨469, false, (35933/62500)⟩, ⟨369, true, (36817/250000)⟩, ⟨136, true, (156249/1000000)⟩, ⟨579, true, (26023/200000)⟩, ⟨467, true, (129433/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [9, 50, 57, 58, 28, 19, 30], ⟨269, true, (8653/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 50, 28, 8, 63, 6, 26], ⟨137, true, (216209/1000000)⟩⟩, ⟨.polynomial 41, [73, 4, 54], ⟨14, true, (171289/500000)⟩⟩, ⟨.polynomial 43, [4, 70, 53], ⟨78, true, (323433/1000000)⟩⟩, ⟨.polynomial 0, [71, 4, 52], ⟨89, true, (413887/1000000)⟩⟩, ⟨.polynomial 44, [15, 70, 66], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 45, [69, 5, 54], ⟨289, true, (28931/62500)⟩⟩, ⟨.polynomial 46, [68, 65, 14], ⟨347, true, (315433/1000000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (315433/1000000)⟩, ⟨289, true, (28931/62500)⟩, ⟨234, true, (305209/1000000)⟩, ⟨89, true, (413887/1000000)⟩, ⟨78, true, (323433/1000000)⟩, ⟨14, true, (171289/500000)⟩, ⟨137, true, (216209/1000000)⟩, ⟨269, true, (8653/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 1, [82, 77, 26, 21, 53], ⟨28, true, (23503/200000)⟩⟩, ⟨.polynomial 49, [3, 34, 21, 69, 47], ⟨239, true, (140769/500000)⟩⟩, ⟨.polynomial 5, [2, 34, 70, 62, 48], ⟨479, true, (109573/1000000)⟩⟩, ⟨.polynomial 8, [84, 73, 8, 23, 52], ⟨13, true, (192927/1000000)⟩⟩, ⟨.polynomial 51, [0, 63, 80, 71, 56], ⟨139, true, (4581/40000)⟩⟩, ⟨.polynomial 54, [33, 63, 9, 71, 22], ⟨67, true, (137453/1000000)⟩⟩, ⟨.polynomial 11, [74, 65, 1, 67, 50], ⟨149, true, (99859/1000000)⟩⟩, ⟨.polynomial 19, [9, 21, 75, 79, 5, 70, 55], ⟨357, true, (148817/1000000)⟩⟩]
def state44 : List Endpoint := [⟨357, true, (148817/1000000)⟩, ⟨149, true, (99859/1000000)⟩, ⟨67, true, (137453/1000000)⟩, ⟨139, true, (4581/40000)⟩, ⟨13, true, (192927/1000000)⟩, ⟨479, true, (109573/1000000)⟩, ⟨239, true, (140769/500000)⟩, ⟨28, true, (23503/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨357, true, (148817/1000000)⟩, ⟨149, true, (99859/1000000)⟩, ⟨67, true, (137453/1000000)⟩, ⟨13, true, (192927/1000000)⟩, ⟨479, true, (109573/1000000)⟩, ⟨28, true, (23503/200000)⟩, ⟨347, true, (315433/1000000)⟩, ⟨289, true, (28931/62500)⟩, ⟨234, true, (305209/1000000)⟩, ⟨89, true, (413887/1000000)⟩, ⟨14, true, (171289/500000)⟩, ⟨137, true, (216209/1000000)⟩, ⟨369, true, (36817/250000)⟩, ⟨579, true, (26023/200000)⟩, ⟨467, true, (129433/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (95283/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨25, true, (351627/1000000)⟩, ⟨379, true, (1311/8000)⟩, ⟨589, false, (43404636719/63001000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨25, false, (171505956620983/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 13, 14, 20, 22, 23, 26, 27, 28, 34, 37, 51, 53, 54, 55, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [8, 16, 45, 19, 17, 4, 22], ⟨279, true, (9361/50000)⟩⟩, ⟨.polynomial 24, [19, 30, 44, 10, 50, 8, 21], ⟨27, true, (8291/50000)⟩⟩, ⟨.polynomial 57, [2, 21, 15], ⟨359, true, (442807/1000000)⟩⟩, ⟨.polynomial 36, [17, 7, 33], ⟨469, true, (166003/500000)⟩⟩, ⟨.polynomial 38, [12], ⟨123, true, (305209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [33, 48, 54, 3, 10, 31], ⟨78, false, (155477/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [0, 37, 52, 8, 57, 42, 41], ⟨456, true, (60407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [32, 48, 51, 22, 50, 7, 43], ⟨567, true, (20173/200000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (20173/200000)⟩, ⟨456, true, (60407/500000)⟩, ⟨78, false, (155477/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨469, true, (166003/500000)⟩, ⟨359, true, (442807/1000000)⟩, ⟨27, true, (8291/50000)⟩, ⟨279, true, (9361/50000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [31, 21, 7, 51, 52, 1, 4], ⟨467, true, (64717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 42, 20, 15, 6, 43, 41], ⟨579, true, (32529/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [31, 14, 29, 16, 13, 20, 57], ⟨17, true, (78301/500000)⟩⟩, ⟨.polynomial 41, [61, 0, 44], ⟨14, true, (171301/500000)⟩⟩, ⟨.polynomial 46, [53, 50, 3], ⟨347, true, (157717/500000)⟩⟩, ⟨.polynomial 48, [5, 3, 43], ⟨569, true, (323981/1000000)⟩⟩, ⟨.polynomial 8, [66, 56, 2, 9, 38], ⟨13, true, (38587/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [36, 19, 34, 2, 0, 3, 62], ⟨17, true, (2447/15625)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (2447/15625)⟩, ⟨13, true, (38587/200000)⟩, ⟨569, true, (323981/1000000)⟩, ⟨347, true, (157717/500000)⟩, ⟨14, true, (171301/500000)⟩, ⟨17, true, (78301/500000)⟩, ⟨579, true, (32529/250000)⟩, ⟨467, true, (64717/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨17, true, (2447/15625)⟩, ⟨569, true, (323981/1000000)⟩, ⟨347, true, (157717/500000)⟩, ⟨467, true, (64717/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨149, true, (99859/1000000)⟩, ⟨369, true, (36817/250000)⟩, ⟨379, true, (1311/8000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 2, 3, 7, 11, 17, 28, 35, 37, 40, 43, 46, 48, 49, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 66, 68] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 41, [24, 0, 13], ⟨14, true, (21413/62500)⟩⟩, ⟨.polynomial 8, [26, 20, 0, 5, 10], ⟨13, true, (96469/500000)⟩⟩, ⟨.polynomial 51, [0, 14, 24, 18, 12], ⟨139, true, (114527/1000000)⟩⟩, ⟨.polynomial 61, [22, 14, 8, 18, 0, 6, 11], ⟨167, true, (87/800)⟩⟩, ⟨.polynomial 62, [17, 7, 0], ⟨146, true, (20699/62500)⟩⟩]
def state47 : List Endpoint := [⟨146, true, (20699/62500)⟩, ⟨167, true, (87/800)⟩, ⟨139, true, (114527/1000000)⟩, ⟨13, true, (96469/500000)⟩, ⟨14, true, (21413/62500)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-323981/1000000),[])]
def factor4 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-157717/500000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-36817/250000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-1311/8000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-20699/62500),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation15
def factor15 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation16
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation16
def factor16 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (323981/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((323981/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (157717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((157717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (36817/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((36817/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (1311/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((1311/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (20699/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((20699/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation16.terms (by simpa [CoordinateRelation16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(129269/250000)), ((31/251),(470329/1000000)), ((647569/1000000),(220/251)), ((647569/1000000),(220/251)), ((647569/1000000),(220/251)), ((647569/1000000),(220/251)), ((241797/500000),(847229/1000000)), ((43301/200000),(545311/1000000)), ((169131/500000),(125403/200000)), ((64829/125000),(156699/200000)), ((837989/1000000),1), ((31/251),(204033/500000)), ((31/251),(258751/1000000)), ((797967/1000000),1)]

def box0 : Box := [((31/251),(524323/1000000)), ((31/251),(470329/1000000)), ((619823/1000000),(220/251)), ((632303/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((110653/250000),(53167/62500)), ((106501/500000),(28487/50000)), ((319203/1000000),(125403/200000)), ((229841/500000),(156699/200000)), ((815561/1000000),1), ((31/251),(26121/62500)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(26121/62500)⟩, ⟨1,3,true,(632303/1000000)⟩, ⟨1,12,false,(13089/50000)⟩, ⟨2,13,true,(779497/1000000)⟩, ⟨3,7,false,(28487/50000)⟩, ⟨4,6,false,(53167/62500)⟩, ⟨5,10,true,(815561/1000000)⟩, ⟨6,8,false,(125403/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(260617/500000)), ((31/251),(470329/1000000)), ((619823/1000000),(220/251)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((89223/200000),(53167/62500)), ((43301/200000),(545311/1000000)), ((2639/8000),(125403/200000)), ((229841/500000),(156699/200000)), ((815561/1000000),1), ((31/251),(26121/62500)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(111497/250000)⟩, ⟨8,8,true,(2639/8000)⟩, ⟨9,7,false,(545311/1000000)⟩, ⟨10,7,true,(43301/200000)⟩, ⟨11,6,true,(89223/200000)⟩, ⟨12,5,true,(632303/1000000)⟩, ⟨13,0,false,(260617/500000)⟩, ⟨14,4,true,(632303/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(260617/500000)), ((31/251),(470329/1000000)), ((632303/1000000),(220/251)), ((320661/500000),(220/251)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((89223/200000),(847229/1000000)), ((43301/200000),(545311/1000000)), ((2639/8000),(125403/200000)), ((126269/250000),(156699/200000)), ((20733/25000),1), ((31/251),(103031/250000)), ((31/251),(260021/1000000)), ((790219/1000000),1)]
def cutGroup2 : List Cut := [⟨15,9,true,(126269/250000)⟩, ⟨16,2,true,(632303/1000000)⟩, ⟨0,11,false,(103031/250000)⟩, ⟨1,3,true,(320661/500000)⟩, ⟨1,12,false,(260021/1000000)⟩, ⟨2,13,true,(790219/1000000)⟩, ⟨4,6,false,(847229/1000000)⟩, ⟨5,10,true,(20733/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(518831/1000000)), ((31/251),(470329/1000000)), ((320661/500000),(220/251)), ((320661/500000),(220/251)), ((320661/500000),(220/251)), ((320661/500000),(220/251)), ((470461/1000000),(847229/1000000)), ((43301/200000),(545311/1000000)), ((167607/500000),(125403/200000)), ((514549/1000000),(156699/200000)), ((20733/25000),1), ((31/251),(204033/500000)), ((31/251),(260021/1000000)), ((790219/1000000),1)]
def cutGroup3 : List Cut := [⟨17,6,true,(470461/1000000)⟩, ⟨8,8,true,(167607/500000)⟩, ⟨12,5,true,(320661/500000)⟩, ⟨13,0,false,(518831/1000000)⟩, ⟨14,4,true,(320661/500000)⟩, ⟨15,9,true,(514549/1000000)⟩, ⟨16,2,true,(320661/500000)⟩, ⟨0,11,false,(204033/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(129269/250000)), ((31/251),(470329/1000000)), ((320661/500000),(220/251)), ((647569/1000000),(220/251)), ((320661/500000),(220/251)), ((647569/1000000),(220/251)), ((241797/500000),(847229/1000000)), ((43301/200000),(545311/1000000)), ((169131/500000),(125403/200000)), ((514549/1000000),(156699/200000)), ((837989/1000000),1), ((31/251),(204033/500000)), ((31/251),(258751/1000000)), ((797967/1000000),1)]
def cutGroup4 : List Cut := [⟨1,3,true,(647569/1000000)⟩, ⟨1,12,false,(258751/1000000)⟩, ⟨2,13,true,(797967/1000000)⟩, ⟨5,10,true,(837989/1000000)⟩, ⟨17,6,true,(241797/500000)⟩, ⟨8,8,true,(169131/500000)⟩, ⟨12,5,true,(647569/1000000)⟩, ⟨13,0,false,(129269/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨14,4,true,(647569/1000000)⟩, ⟨15,9,true,(64829/125000)⟩, ⟨16,2,true,(647569/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact coordinate_bounds p hbox hs hstate47


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,7,8) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((420231545357/31375000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43978694819/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-128531367769/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2386115719/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-26078568773/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-41754537/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11041858293/100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4021388143991/31375000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-11278545429/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-31685502961/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1395992419/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-10277/500000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-987750931/10000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1582357429447/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (1,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43152018773/63001000000)⟩, ⟨489, false, (42840607591/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (71068554390027/125500000000000)⟩, ⟨378, false, (402345596607/1000000000000)⟩, ⟨139, false, (119592160706069/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (352431/1000000)⟩, ⟨129, false, (166658823059/500000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51142265611/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨37, false, (8264679523/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13105842089/15750250000)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨24, false, (43054075165249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (194409/500000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (4009871767611/12550000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116181109050011/251000000000000)⟩, ⟨249, true, (559671332739/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (128531367769/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨34, true, (116181109050011/251000000000000)⟩, ⟨29, true, (24736977/251000000)⟩, ⟨28, true, (25977659/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43152018773/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43152018773/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (42840607591/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42840607591/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (71068554390027/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((71068554390027/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (402345596607/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((402345596607/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (119592160706069/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((119592160706069/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (352431/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((352431/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51142265611/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51142265611/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (352431/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((352431/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (166658823059/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((166658823059/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51142265611/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51142265611/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (44648450331/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((44648450331/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8264679523/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8264679523/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (13105842089/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((13105842089/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (42691785915249/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((42691785915249/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (43054075165249/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((43054075165249/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (194409/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-194409/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (647569/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-647569/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (4009871767611/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-4009871767611/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (116181109050011/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-116181109050011/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (559671332739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-559671332739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (647569/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-647569/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (128531367769/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-128531367769/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (61685328298729/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-61685328298729/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (647569/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-647569/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (116181109050011/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-116181109050011/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (24736977/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-24736977/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (25977659/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-25977659/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 1 3 4 7 9
def clause : Clause := [[(-1,[347, 129]), (-1,[479, 123]), (-1,[379, 124]), (1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (-1,[689, 37]), (-1,[89, 367]), (1,[69, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (-1,[457, 239]), (-1,[257, 349]), (1,[247, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (-1,[349, 257]), (1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 67, 28], ⟨89, true, (314531/1000000)⟩⟩, ⟨.polynomial 1, [78, 67, 77, 72, 18], ⟨37, true, (215997/1000000)⟩⟩, ⟨.polynomial 2, [86, 64, 84, 67, 28], ⟨123, true, (125591/1000000)⟩⟩, ⟨.polynomial 3, [87, 53, 78, 68, 27], ⟨239, true, (79983/500000)⟩⟩, ⟨.polynomial 4, [55, 42, 54, 43, 13], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [76, 62, 75, 63, 30], ⟨578, true, (33251/250000)⟩⟩, ⟨.polynomial 6, [88, 59, 79, 3, 21], ⟨13, true, (113613/1000000)⟩⟩, ⟨.polynomial 7, [89, 42, 76, 66, 18], ⟨15, true, (31019/200000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (31019/200000)⟩, ⟨13, true, (113613/1000000)⟩, ⟨578, true, (33251/250000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨239, true, (79983/500000)⟩, ⟨123, true, (125591/1000000)⟩, ⟨37, true, (215997/1000000)⟩, ⟨89, true, (314531/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 46, 77, 58, 27], ⟨139, true, (107663/1000000)⟩⟩, ⟨.polynomial 9, [84, 44, 78, 57, 14], ⟨59, true, (123861/1000000)⟩⟩, ⟨.polynomial 10, [60, 45, 1, 50, 16], ⟨149, true, (99011/1000000)⟩⟩, ⟨.polynomial 11, [56, 1, 38, 88, 55, 82, 28], ⟨379, true, (137739/1000000)⟩⟩, ⟨.polynomial 12, [63, 68, 7, 9, 0, 74, 20], ⟨127, true, (157813/1000000)⟩⟩, ⟨.polynomial 13, [87, 68, 54, 94, 83, 74, 33], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 14, [82, 2, 42, 12, 13, 61, 18], ⟨69, true, (77233/500000)⟩⟩, ⟨.polynomial 15, [78, 3, 57, 11, 73, 65, 21], ⟨247, true, (137239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (137239/1000000)⟩, ⟨69, true, (77233/500000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨127, true, (157813/1000000)⟩, ⟨379, true, (137739/1000000)⟩, ⟨149, true, (99011/1000000)⟩, ⟨59, true, (123861/1000000)⟩, ⟨139, true, (107663/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 5, 43, 69, 60, 55, 18], ⟨379, true, (156859/1000000)⟩⟩, ⟨.polynomial 17, [101, 60, 94, 78, 100, 69, 33], ⟨46, true, (31481/250000)⟩⟩, ⟨.polynomial 18, [83, 51, 68, 76, 14, 60, 31], ⟨357, true, (30053/250000)⟩⟩, ⟨.polynomial 19, [96, 48, 9, 66, 94, 53, 25], ⟨67, true, (12563/100000)⟩⟩, ⟨.polynomial 20, [97, 50, 1, 88, 91, 66, 42], ⟨568, true, (61023/500000)⟩⟩, ⟨.polynomial 21, [99, 53, 94, 4, 14, 16, 30], ⟨79, true, (4497/40000)⟩⟩, ⟨.polynomial 22, [87, 54, 84, 5, 19, 17, 31], ⟨279, true, (80143/500000)⟩⟩, ⟨.polynomial 23, [106, 50, 81, 22, 94, 77, 23], ⟨27, true, (123971/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (123971/1000000)⟩, ⟨279, true, (80143/500000)⟩, ⟨79, true, (4497/40000)⟩, ⟨568, true, (61023/500000)⟩, ⟨67, true, (12563/100000)⟩, ⟨357, true, (30053/250000)⟩, ⟨46, true, (31481/250000)⟩, ⟨379, true, (156859/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 51, 63, 23, 96, 55, 25], ⟨17, true, (93893/1000000)⟩⟩, ⟨.polynomial 25, [78, 52, 64, 69, 76, 56, 26], ⟨137, true, (171229/1000000)⟩⟩, ⟨.polynomial 26, [78, 53, 73, 62, 77, 54, 29], ⟨467, true, (3341/31250)⟩⟩, ⟨.polynomial 27, [3, 98, 85], ⟨25, true, (309971/1000000)⟩⟩, ⟨.polynomial 28, [100, 3, 67], ⟨14, true, (279893/1000000)⟩⟩, ⟨.polynomial 29, [100, 46, 23], ⟨78, false, (650491/1000000)⟩⟩, ⟨.polynomial 30, [10, 98, 60], ⟨78, true, (31163/100000)⟩⟩, ⟨.polynomial 31, [99, 16, 59], ⟨89, true, (170233/500000)⟩⟩]
def state3 : List Endpoint := [⟨89, true, (170233/500000)⟩, ⟨78, true, (31163/100000)⟩, ⟨78, false, (650491/1000000)⟩, ⟨14, true, (279893/1000000)⟩, ⟨25, true, (309971/1000000)⟩, ⟨467, true, (3341/31250)⟩, ⟨137, true, (171229/1000000)⟩, ⟨17, true, (93893/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨89, true, (170233/500000)⟩, ⟨78, true, (31163/100000)⟩, ⟨78, false, (650491/1000000)⟩, ⟨14, true, (279893/1000000)⟩, ⟨25, true, (309971/1000000)⟩, ⟨467, true, (3341/31250)⟩, ⟨137, true, (171229/1000000)⟩, ⟨27, true, (123971/1000000)⟩, ⟨279, true, (80143/500000)⟩, ⟨79, true, (4497/40000)⟩, ⟨568, true, (61023/500000)⟩, ⟨67, true, (12563/100000)⟩, ⟨357, true, (30053/250000)⟩, ⟨46, true, (31481/250000)⟩, ⟨379, true, (156859/1000000)⟩, ⟨247, true, (137239/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨127, true, (157813/1000000)⟩, ⟨149, true, (99011/1000000)⟩, ⟨139, true, (107663/1000000)⟩, ⟨15, true, (31019/200000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨239, true, (79983/500000)⟩, ⟨37, true, (215997/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (352431/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (559671332739/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨34, true, (116181109050011/251000000000000)⟩, ⟨29, true, (24736977/251000000)⟩, ⟨28, true, (25977659/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 27, 28, 30, 32, 34, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 55, 57, 59, 60, 61, 62, 65, 67, 69, 71, 72, 73, 74, 77, 78, 79, 81, 82, 84, 85, 87, 88, 90, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 114, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 60, 10], ⟨258, true, (69341/200000)⟩⟩, ⟨.polynomial 33, [63, 9, 47], ⟨259, true, (173143/500000)⟩⟩, ⟨.polynomial 34, [32, 59, 52], ⟨359, true, (434569/1000000)⟩⟩, ⟨.polynomial 35, [61, 58, 8], ⟨347, true, (18307/62500)⟩⟩, ⟨.polynomial 36, [32, 18, 25], ⟨347, false, (68959/125000)⟩⟩, ⟨.polynomial 37, [10, 26, 49], ⟨469, true, (303151/1000000)⟩⟩, ⟨.polynomial 38, [59, 8], ⟨38, true, (101593/1000000)⟩⟩, ⟨.polynomial 39, [75], ⟨123, true, (279/1000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨38, true, (101593/1000000)⟩, ⟨469, true, (303151/1000000)⟩, ⟨347, false, (68959/125000)⟩, ⟨347, true, (18307/62500)⟩, ⟨359, true, (434569/1000000)⟩, ⟨259, true, (173143/500000)⟩, ⟨258, true, (69341/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [28], ⟨13, true, (31019/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [50, 71, 81, 16, 90, 49], ⟨37, false, (624157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [51, 72, 82, 17, 89, 46], ⟨78, false, (622723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 73, 83, 18, 82, 10], ⟨578, true, (142259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 24, 84, 35, 82, 31, 59], ⟨179, true, (18911/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 61, 82, 26, 94, 81, 80], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [50, 2, 15, 86, 90, 7], ⟨37, true, (241017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [51, 3, 16, 87, 54, 42], ⟨378, false, (365671/1000000)⟩⟩]
def state5 : List Endpoint := [⟨378, false, (365671/1000000)⟩, ⟨37, true, (241017/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨179, true, (18911/200000)⟩, ⟨578, true, (142259/1000000)⟩, ⟨78, false, (622723/1000000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨13, true, (31019/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [52, 4, 17, 88, 52], ⟨578, false, (94373/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 62, 86, 28, 91, 69, 68], ⟨456, true, (60389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 67, 35, 33, 16, 68, 65], ⟨579, true, (59937/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [52, 67, 79, 83, 81, 71, 7], ⟨567, true, (99941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [51, 1, 28, 82, 84, 2, 14], ⟨467, true, (31217/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [50, 70, 27, 17, 78, 39], ⟨479, true, (26681/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 71, 28, 18, 19, 72, 69], ⟨579, true, (64621/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [18, 2, 78, 81, 45, 86, 31], ⟨269, true, (227401/1000000)⟩⟩]
def state6 : List Endpoint := [⟨269, true, (227401/1000000)⟩, ⟨579, true, (64621/500000)⟩, ⟨479, true, (26681/250000)⟩, ⟨467, true, (31217/250000)⟩, ⟨567, true, (99941/1000000)⟩, ⟨579, true, (59937/500000)⟩, ⟨456, true, (60389/500000)⟩, ⟨578, false, (94373/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [19, 3, 79, 82, 83, 30], ⟨136, true, (72929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [20, 4, 80, 83, 82, 39], ⟨369, true, (35859/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [54, 20, 0, 84, 54], ⟨469, false, (287667/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 5, 41, 23, 18, 30, 97], ⟨17, true, (137277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [56, 6, 42, 24, 20, 93, 89], ⟨127, true, (224613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [57, 7, 43, 25, 57], ⟨347, false, (548187/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [56, 7, 44, 42, 111, 34, 108], ⟨27, true, (27817/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [15, 76, 85, 86, 107, 103, 102], ⟨56, true, (96723/250000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (96723/250000)⟩, ⟨27, true, (27817/200000)⟩, ⟨347, false, (548187/1000000)⟩, ⟨127, true, (224613/1000000)⟩, ⟨17, true, (137277/1000000)⟩, ⟨469, false, (287667/500000)⟩, ⟨369, true, (35859/250000)⟩, ⟨136, true, (72929/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨56, true, (96723/250000)⟩, ⟨27, true, (27817/200000)⟩, ⟨347, false, (548187/1000000)⟩, ⟨127, true, (224613/1000000)⟩, ⟨17, true, (137277/1000000)⟩, ⟨469, false, (287667/500000)⟩, ⟨369, true, (35859/250000)⟩, ⟨136, true, (72929/500000)⟩, ⟨269, true, (227401/1000000)⟩, ⟨579, true, (64621/500000)⟩, ⟨479, true, (26681/250000)⟩, ⟨467, true, (31217/250000)⟩, ⟨567, true, (99941/1000000)⟩, ⟨456, true, (60389/500000)⟩, ⟨578, false, (94373/200000)⟩, ⟨378, false, (365671/1000000)⟩, ⟨37, true, (241017/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨179, true, (18911/200000)⟩, ⟨78, false, (622723/1000000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (101593/1000000)⟩, ⟨89, true, (170233/500000)⟩, ⟨78, true, (31163/100000)⟩, ⟨79, true, (4497/40000)⟩, ⟨149, true, (99011/1000000)⟩, ⟨139, true, (107663/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (559671332739/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨34, true, (116181109050011/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 32, 33, 41, 50, 51, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [15, 47, 55, 56, 16, 24], ⟨67, true, (140553/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [16, 48, 56, 57, 75, 26, 24], ⟨69, true, (51083/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [17, 49, 57, 58, 33, 16], ⟨568, false, (160741/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 49, 13, 14, 63, 10, 30], ⟨137, true, (104763/500000)⟩⟩, ⟨.polynomial 41, [5, 75, 66], ⟨25, true, (65017/200000)⟩⟩, ⟨.polynomial 42, [77, 9, 55], ⟨14, true, (323277/1000000)⟩⟩, ⟨.polynomial 43, [5, 74, 53], ⟨78, true, (326553/1000000)⟩⟩, ⟨.polynomial 0, [75, 5, 52], ⟨89, true, (97583/250000)⟩⟩]
def state8 : List Endpoint := [⟨89, true, (97583/250000)⟩, ⟨78, true, (326553/1000000)⟩, ⟨14, true, (323277/1000000)⟩, ⟨25, true, (65017/200000)⟩, ⟨137, true, (104763/500000)⟩, ⟨568, false, (160741/500000)⟩, ⟨69, true, (51083/250000)⟩, ⟨67, true, (140553/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [25, 72, 67], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 45, [70, 17, 54], ⟨289, true, (413401/1000000)⟩⟩, ⟨.polynomial 46, [69, 66, 21], ⟨347, true, (77717/250000)⟩⟩, ⟨.polynomial 47, [66, 17, 56], ⟨389, true, (82359/250000)⟩⟩, ⟨.polynomial 48, [24, 21, 58], ⟨569, true, (322183/1000000)⟩⟩, ⟨.polynomial 49, [91, 83, 8, 35, 55], ⟨28, true, (27829/250000)⟩⟩, ⟨.polynomial 1, [89, 7, 36, 85, 52], ⟨37, true, (126021/500000)⟩⟩, ⟨.polynomial 50, [6, 42, 36, 73, 48], ⟨239, true, (129001/500000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (129001/500000)⟩, ⟨37, true, (126021/500000)⟩, ⟨28, true, (27829/250000)⟩, ⟨569, true, (322183/1000000)⟩, ⟨389, true, (82359/250000)⟩, ⟨347, true, (77717/250000)⟩, ⟨289, true, (413401/1000000)⟩, ⟨234, true, (75493/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [76, 72, 75, 12, 18], ⟨136, true, (153283/1000000)⟩⟩, ⟨.polynomial 4, [6, 43, 75, 67, 50], ⟨479, true, (6797/62500)⟩⟩, ⟨.polynomial 6, [95, 78, 12, 39, 54], ⟨13, true, (8827/50000)⟩⟩, ⟨.polynomial 52, [0, 67, 88, 76, 58], ⟨139, true, (58063/500000)⟩⟩, ⟨.polynomial 53, [20, 65, 88, 7, 17], ⟨69, true, (51281/250000)⟩⟩, ⟨.polynomial 54, [6, 68, 14, 77, 36], ⟨67, true, (9197/62500)⟩⟩, ⟨.polynomial 10, [80, 70, 2, 73, 52], ⟨149, true, (12507/125000)⟩⟩, ⟨.polynomial 55, [89, 6, 36, 44, 87, 80, 56], ⟨256, true, (137527/1000000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (137527/1000000)⟩, ⟨149, true, (12507/125000)⟩, ⟨67, true, (9197/62500)⟩, ⟨69, true, (51281/250000)⟩, ⟨139, true, (58063/500000)⟩, ⟨13, true, (8827/50000)⟩, ⟨479, true, (6797/62500)⟩, ⟨136, true, (153283/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [78, 1, 68, 84, 12, 74, 53], ⟨379, true, (6539/40000)⟩⟩, ⟨.polynomial 17, [103, 38, 100, 89, 20, 84, 62], ⟨46, true, (135047/1000000)⟩⟩, ⟨.polynomial 18, [17, 35, 84, 88, 10, 79, 61], ⟨357, true, (72769/500000)⟩⟩, ⟨.polynomial 20, [102, 74, 0, 95, 98, 82, 24], ⟨37, true, (256337/1000000)⟩⟩, ⟨.polynomial 20, [103, 75, 1, 96, 99, 83, 48], ⟨568, true, (13203/100000)⟩⟩, ⟨.polynomial 21, [105, 47, 23, 4, 10, 11, 62], ⟨79, true, (33033/250000)⟩⟩, ⟨.polynomial 22, [21, 48, 95, 5, 51, 12, 63], ⟨279, true, (187971/1000000)⟩⟩, ⟨.polynomial 23, [26, 75, 93, 23, 102, 21, 59], ⟨27, true, (38317/250000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (38317/250000)⟩, ⟨279, true, (187971/1000000)⟩, ⟨79, true, (33033/250000)⟩, ⟨568, true, (13203/100000)⟩, ⟨37, true, (256337/1000000)⟩, ⟨357, true, (72769/500000)⟩, ⟨46, true, (135047/1000000)⟩, ⟨379, true, (6539/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨27, true, (38317/250000)⟩, ⟨279, true, (187971/1000000)⟩, ⟨79, true, (33033/250000)⟩, ⟨568, true, (13203/100000)⟩, ⟨37, true, (256337/1000000)⟩, ⟨357, true, (72769/500000)⟩, ⟨46, true, (135047/1000000)⟩, ⟨379, true, (6539/40000)⟩, ⟨256, true, (137527/1000000)⟩, ⟨149, true, (12507/125000)⟩, ⟨67, true, (9197/62500)⟩, ⟨69, true, (51281/250000)⟩, ⟨139, true, (58063/500000)⟩, ⟨13, true, (8827/50000)⟩, ⟨479, true, (6797/62500)⟩, ⟨239, true, (129001/500000)⟩, ⟨28, true, (27829/250000)⟩, ⟨347, true, (77717/250000)⟩, ⟨234, true, (75493/250000)⟩, ⟨14, true, (323277/1000000)⟩, ⟨137, true, (104763/500000)⟩, ⟨127, true, (224613/1000000)⟩, ⟨579, true, (64621/500000)⟩, ⟨467, true, (31217/250000)⟩, ⟨78, false, (622723/1000000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (559671332739/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 23, 26, 28, 35, 41, 43, 51, 52, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [0, 69, 60], ⟨25, true, (84817/250000)⟩⟩, ⟨.polynomial 30, [11, 67, 46], ⟨78, true, (10411/31250)⟩⟩, ⟨.polynomial 31, [68, 13, 45], ⟨89, true, (97781/250000)⟩⟩, ⟨.polynomial 32, [11, 62, 6], ⟨258, true, (362557/1000000)⟩⟩, ⟨.polynomial 36, [34, 11, 18], ⟨347, false, (539543/1000000)⟩⟩, ⟨.polynomial 56, [10, 12, 27], ⟨359, true, (87651/200000)⟩⟩, ⟨.polynomial 37, [29, 20, 50], ⟨469, true, (16331/50000)⟩⟩, ⟨.polynomial 38, [59, 31], ⟨38, true, (54583/500000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (54583/500000)⟩, ⟨469, true, (16331/50000)⟩, ⟨359, true, (87651/200000)⟩, ⟨347, false, (539543/1000000)⟩, ⟨258, true, (362557/1000000)⟩, ⟨89, true, (97781/250000)⟩, ⟨78, true, (10411/31250)⟩, ⟨25, true, (84817/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [26], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [50, 69, 78, 9, 25, 45], ⟨78, false, (310827/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 70, 79, 10, 78, 6], ⟨578, true, (5777/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 16, 80, 15, 78, 23, 57], ⟨179, true, (95453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [50, 59, 78, 18, 87, 30, 77], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [49, 2, 11, 82, 86, 5], ⟨37, true, (257721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 3, 12, 83, 53, 43], ⟨378, false, (181681/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [51, 4, 13, 84, 51], ⟨578, false, (450343/1000000)⟩⟩]
def state13 : List Endpoint := [⟨578, false, (450343/1000000)⟩, ⟨378, false, (181681/500000)⟩, ⟨37, true, (257721/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨179, true, (95453/1000000)⟩, ⟨578, true, (5777/40000)⟩, ⟨78, false, (310827/500000)⟩, ⟨123, true, (75493/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 61, 82, 26, 87, 67, 66], ⟨456, true, (4833/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [49, 39, 18, 77, 79, 0, 10], ⟨467, true, (128799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [49, 66, 38, 35, 74, 27], ⟨479, true, (109123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 67, 39, 36, 13, 68, 65], ⟨579, true, (129633/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [15, 2, 74, 77, 11, 83, 41], ⟨126, true, (19749/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [16, 3, 75, 78, 36, 82, 22], ⟨269, true, (268757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 4, 76, 79, 80, 42], ⟨136, true, (155739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [18, 5, 77, 80, 79, 30], ⟨369, true, (147801/1000000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (147801/1000000)⟩, ⟨136, true, (155739/1000000)⟩, ⟨269, true, (268757/1000000)⟩, ⟨126, true, (19749/62500)⟩, ⟨579, true, (129633/1000000)⟩, ⟨479, true, (109123/1000000)⟩, ⟨467, true, (128799/1000000)⟩, ⟨456, true, (4833/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [54, 17, 0, 81, 54], ⟨469, false, (570969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 6, 32, 42, 38, 44, 92], ⟨17, true, (150603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [56, 7, 33, 43, 56], ⟨347, false, (134793/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [12, 72, 80, 81, 13, 25], ⟨67, true, (151229/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [13, 73, 81, 82, 100, 30, 25], ⟨69, true, (227501/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [14, 74, 82, 83, 58, 13], ⟨568, false, (310021/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [5, 74, 11, 12, 88, 7, 42], ⟨137, true, (217821/1000000)⟩⟩, ⟨.polynomial 42, [101, 5, 79], ⟨14, true, (336603/1000000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (336603/1000000)⟩, ⟨137, true, (217821/1000000)⟩, ⟨568, false, (310021/1000000)⟩, ⟨69, true, (227501/1000000)⟩, ⟨67, true, (151229/1000000)⟩, ⟨347, false, (134793/250000)⟩, ⟨17, true, (150603/1000000)⟩, ⟨469, false, (570969/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨14, true, (336603/1000000)⟩, ⟨137, true, (217821/1000000)⟩, ⟨568, false, (310021/1000000)⟩, ⟨69, true, (227501/1000000)⟩, ⟨67, true, (151229/1000000)⟩, ⟨347, false, (134793/250000)⟩, ⟨369, true, (147801/1000000)⟩, ⟨269, true, (268757/1000000)⟩, ⟨126, true, (19749/62500)⟩, ⟨579, true, (129633/1000000)⟩, ⟨467, true, (128799/1000000)⟩, ⟨456, true, (4833/40000)⟩, ⟨378, false, (181681/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨179, true, (95453/1000000)⟩, ⟨78, false, (310827/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (54583/500000)⟩, ⟨25, true, (84817/250000)⟩, ⟨149, true, (12507/125000)⟩, ⟨139, true, (58063/500000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15, 17, 19, 20, 22, 23, 24, 31, 41, 44, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [4, 61, 41], ⟨78, true, (337229/1000000)⟩⟩, ⟨.polynomial 0, [62, 4, 40], ⟨89, true, (413501/1000000)⟩⟩, ⟨.polynomial 44, [15, 59, 55], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 45, [58, 10, 42], ⟨289, true, (454757/1000000)⟩⟩, ⟨.polynomial 46, [57, 54, 14], ⟨347, true, (314799/1000000)⟩⟩, ⟨.polynomial 47, [54, 11, 44], ⟨389, true, (333801/1000000)⟩⟩, ⟨.polynomial 49, [76, 69, 24, 23, 42], ⟨28, true, (115891/1000000)⟩⟩, ⟨.polynomial 1, [75, 6, 24, 71, 39], ⟨37, true, (260733/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (260733/1000000)⟩, ⟨28, true, (115891/1000000)⟩, ⟨389, true, (333801/1000000)⟩, ⟨347, true, (314799/1000000)⟩, ⟨289, true, (454757/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨89, true, (413501/1000000)⟩, ⟨78, true, (337229/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [5, 28, 24, 60, 35], ⟨239, true, (139741/500000)⟩⟩, ⟨.polynomial 51, [63, 59, 62, 10, 14], ⟨136, true, (39319/250000)⟩⟩, ⟨.polynomial 4, [5, 29, 62, 54, 37], ⟨479, true, (27393/250000)⟩⟩, ⟨.polynomial 6, [80, 65, 11, 27, 41], ⟨13, true, (189603/1000000)⟩⟩, ⟨.polynomial 52, [0, 54, 74, 63, 45], ⟨139, true, (117967/1000000)⟩⟩, ⟨.polynomial 54, [5, 54, 12, 63, 25], ⟨67, true, (38261/250000)⟩⟩, ⟨.polynomial 10, [66, 56, 1, 59, 38], ⟨149, true, (25071/250000)⟩⟩, ⟨.polynomial 57, [0, 28, 2, 72, 67, 23, 42], ⟨269, true, (276303/1000000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (276303/1000000)⟩, ⟨149, true, (25071/250000)⟩, ⟨67, true, (38261/250000)⟩, ⟨139, true, (117967/1000000)⟩, ⟨13, true, (189603/1000000)⟩, ⟨479, true, (27393/250000)⟩, ⟨136, true, (39319/250000)⟩, ⟨239, true, (139741/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [75, 6, 27, 32, 73, 67, 43], ⟨256, true, (141499/1000000)⟩⟩, ⟨.polynomial 58, [16, 2, 55, 17, 15, 61, 40], ⟨79, true, (34389/250000)⟩⟩, ⟨.polynomial 16, [66, 3, 56, 72, 12, 62, 41], ⟨379, true, (164099/1000000)⟩⟩, ⟨.polynomial 17, [89, 30, 87, 76, 37, 72, 50], ⟨46, true, (27361/200000)⟩⟩, ⟨.polynomial 18, [17, 29, 72, 76, 11, 67, 49], ⟨357, true, (148371/1000000)⟩⟩, ⟨.polynomial 20, [89, 62, 0, 82, 85, 70, 23], ⟨37, true, (266663/1000000)⟩⟩, ⟨.polynomial 20, [90, 63, 1, 83, 86, 71, 43], ⟨568, true, (33113/250000)⟩⟩, ⟨.polynomial 22, [20, 37, 81, 4, 39, 12, 50], ⟨279, true, (192183/1000000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (192183/1000000)⟩, ⟨568, true, (33113/250000)⟩, ⟨37, true, (266663/1000000)⟩, ⟨357, true, (148371/1000000)⟩, ⟨46, true, (27361/200000)⟩, ⟨379, true, (164099/1000000)⟩, ⟨79, true, (34389/250000)⟩, ⟨256, true, (141499/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [42, 62, 80, 22, 88, 20, 46], ⟨27, true, (32791/200000)⟩⟩, ⟨.polynomial 27, [0, 89, 81], ⟨25, true, (69991/200000)⟩⟩, ⟨.polynomial 30, [12, 87, 67], ⟨78, true, (84761/250000)⟩⟩, ⟨.polynomial 32, [10, 82, 4], ⟨258, true, (366951/1000000)⟩⟩, ⟨.polynomial 59, [83, 12, 67], ⟨289, true, (462303/1000000)⟩⟩, ⟨.polynomial 36, [55, 10, 18], ⟨347, false, (538099/1000000)⟩⟩, ⟨.polynomial 56, [9, 11, 39], ⟨359, true, (442103/1000000)⟩⟩, ⟨.polynomial 37, [41, 20, 71], ⟨469, true, (331371/1000000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (331371/1000000)⟩, ⟨359, true, (442103/1000000)⟩, ⟨347, false, (538099/1000000)⟩, ⟨289, true, (462303/1000000)⟩, ⟨258, true, (366951/1000000)⟩, ⟨78, true, (84761/250000)⟩, ⟨25, true, (69991/200000)⟩, ⟨27, true, (32791/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [80, 47], ⟨38, true, (54729/500000)⟩⟩, ⟨.polynomial 39, [30], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [71, 90, 98, 9, 27, 66], ⟨78, false, (155257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 91, 99, 10, 98, 7], ⟨578, true, (72513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 15, 100, 14, 98, 23, 78], ⟨179, true, (95649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [71, 80, 98, 17, 107, 34, 97], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [70, 2, 11, 102, 73, 63], ⟨378, false, (362729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [71, 3, 12, 103, 71], ⟨578, false, (444451/1000000)⟩⟩]
def state20 : List Endpoint := [⟨578, false, (444451/1000000)⟩, ⟨378, false, (362729/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨179, true, (95649/1000000)⟩, ⟨578, true, (72513/500000)⟩, ⟨78, false, (155257/250000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨38, true, (54729/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨578, false, (444451/1000000)⟩, ⟨378, false, (362729/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨179, true, (95649/1000000)⟩, ⟨78, false, (155257/250000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨38, true, (54729/500000)⟩, ⟨469, true, (331371/1000000)⟩, ⟨359, true, (442103/1000000)⟩, ⟨347, false, (538099/1000000)⟩, ⟨289, true, (462303/1000000)⟩, ⟨78, true, (84761/250000)⟩, ⟨25, true, (69991/200000)⟩, ⟨279, true, (192183/1000000)⟩, ⟨37, true, (266663/1000000)⟩, ⟨379, true, (164099/1000000)⟩, ⟨79, true, (34389/250000)⟩, ⟨149, true, (25071/250000)⟩, ⟨67, true, (38261/250000)⟩, ⟨139, true, (117967/1000000)⟩, ⟨13, true, (189603/1000000)⟩, ⟨239, true, (139741/500000)⟩, ⟨347, true, (314799/1000000)⟩, ⟨89, true, (413501/1000000)⟩, ⟨14, true, (336603/1000000)⟩, ⟨137, true, (217821/1000000)⟩, ⟨579, true, (129633/1000000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 21, 22, 25, 26, 27, 28, 31, 35, 38, 40, 41, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 47, 67, 18, 72, 53, 52], ⟨456, true, (120853/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [35, 27, 14, 63, 64, 0, 8], ⟨467, true, (129549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [35, 52, 27, 24, 60, 19], ⟨479, true, (54827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 53, 28, 25, 11, 54, 51], ⟨579, true, (130041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 2, 60, 63, 64, 29], ⟨136, true, (15759/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 3, 61, 64, 63, 20], ⟨369, true, (29661/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [38, 13, 0, 65, 38], ⟨469, false, (114093/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 4, 22, 29, 27, 31, 75], ⟨17, true, (155293/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (155293/1000000)⟩, ⟨469, false, (114093/200000)⟩, ⟨369, true, (29661/200000)⟩, ⟨136, true, (15759/100000)⟩, ⟨579, true, (130041/1000000)⟩, ⟨479, true, (54827/500000)⟩, ⟨467, true, (129549/1000000)⟩, ⟨456, true, (120853/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [40, 5, 23, 30, 40], ⟨347, false, (538017/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 56, 64, 65, 23, 20], ⟨67, true, (155297/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [11, 57, 65, 66, 83, 26, 33], ⟨69, true, (236047/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [12, 58, 66, 67, 32, 24, 21], ⟨269, true, (283821/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 59, 67, 68, 43, 12], ⟨568, false, (153453/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 59, 10, 11, 73, 8, 32], ⟨137, true, (219491/1000000)⟩⟩, ⟨.polynomial 42, [85, 6, 64], ⟨14, true, (341293/1000000)⟩⟩, ⟨.polynomial 43, [5, 82, 62], ⟨78, true, (341297/1000000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (341297/1000000)⟩, ⟨14, true, (341293/1000000)⟩, ⟨137, true, (219491/1000000)⟩, ⟨568, false, (153453/500000)⟩, ⟨269, true, (283821/1000000)⟩, ⟨69, true, (236047/1000000)⟩, ⟨67, true, (155297/1000000)⟩, ⟨347, false, (538017/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [83, 5, 61], ⟨89, true, (422047/1000000)⟩⟩, ⟨.polynomial 44, [19, 80, 76], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 45, [79, 6, 63], ⟨289, true, (469821/1000000)⟩⟩, ⟨.polynomial 46, [78, 75, 17], ⟨347, true, (315549/1000000)⟩⟩, ⟨.polynomial 47, [75, 14, 65], ⟨389, true, (66861/200000)⟩⟩, ⟨.polynomial 49, [97, 90, 33, 27, 63], ⟨28, true, (117339/1000000)⟩⟩, ⟨.polynomial 50, [4, 41, 27, 80, 55], ⟨239, true, (17651/62500)⟩⟩, ⟨.polynomial 51, [83, 79, 82, 9, 14], ⟨136, true, (157903/1000000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (157903/1000000)⟩, ⟨239, true, (17651/62500)⟩, ⟨28, true, (117339/1000000)⟩, ⟨389, true, (66861/200000)⟩, ⟨347, true, (315549/1000000)⟩, ⟨289, true, (469821/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨89, true, (422047/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 4, [4, 41, 82, 74, 57], ⟨479, true, (5487/50000)⟩⟩, ⟨.polynomial 6, [100, 85, 10, 30, 61], ⟨13, true, (48081/250000)⟩⟩, ⟨.polynomial 52, [0, 74, 94, 83, 65], ⟨139, true, (2367/20000)⟩⟩, ⟨.polynomial 54, [41, 74, 11, 83, 28], ⟨67, true, (77937/500000)⟩⟩, ⟨.polynomial 10, [86, 76, 1, 79, 58], ⟨149, true, (100331/1000000)⟩⟩, ⟨.polynomial 55, [94, 5, 28, 34, 92, 86, 62], ⟨256, true, (17753/125000)⟩⟩, ⟨.polynomial 58, [14, 1, 74, 15, 13, 80, 59], ⟨79, true, (69877/500000)⟩⟩, ⟨.polynomial 16, [85, 2, 75, 91, 10, 81, 60], ⟨379, true, (82089/500000)⟩⟩]
def state24 : List Endpoint := [⟨379, true, (82089/500000)⟩, ⟨79, true, (69877/500000)⟩, ⟨256, true, (17753/125000)⟩, ⟨149, true, (100331/1000000)⟩, ⟨67, true, (77937/500000)⟩, ⟨139, true, (2367/20000)⟩, ⟨13, true, (48081/250000)⟩, ⟨479, true, (5487/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨379, true, (82089/500000)⟩, ⟨79, true, (69877/500000)⟩, ⟨256, true, (17753/125000)⟩, ⟨149, true, (100331/1000000)⟩, ⟨67, true, (77937/500000)⟩, ⟨139, true, (2367/20000)⟩, ⟨13, true, (48081/250000)⟩, ⟨479, true, (5487/50000)⟩, ⟨239, true, (17651/62500)⟩, ⟨28, true, (117339/1000000)⟩, ⟨347, true, (315549/1000000)⟩, ⟨289, true, (469821/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨89, true, (422047/1000000)⟩, ⟨14, true, (341293/1000000)⟩, ⟨137, true, (219491/1000000)⟩, ⟨568, false, (153453/500000)⟩, ⟨579, true, (130041/1000000)⟩, ⟨467, true, (129549/1000000)⟩, ⟨456, true, (120853/1000000)⟩, ⟨179, true, (95649/1000000)⟩, ⟨78, false, (155257/250000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨25, true, (69991/200000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 28, 30, 31, 35, 36, 37, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [73, 19, 71, 60, 23, 56, 34], ⟨46, true, (8633/62500)⟩⟩, ⟨.polynomial 18, [13, 18, 56, 60, 9, 51, 33], ⟨357, true, (148877/1000000)⟩⟩, ⟨.polynomial 20, [73, 46, 0, 66, 69, 54, 18], ⟨37, true, (269523/1000000)⟩⟩, ⟨.polynomial 20, [74, 47, 1, 67, 70, 55, 27], ⟨568, true, (8283/62500)⟩⟩, ⟨.polynomial 22, [16, 24, 65, 4, 26, 11, 34], ⟨279, true, (192761/1000000)⟩⟩, ⟨.polynomial 23, [28, 46, 64, 18, 72, 16, 30], ⟨27, true, (42153/250000)⟩⟩, ⟨.polynomial 27, [0, 73, 65], ⟨25, true, (88653/250000)⟩⟩, ⟨.polynomial 30, [11, 71, 51], ⟨78, true, (170937/500000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (170937/500000)⟩, ⟨25, true, (88653/250000)⟩, ⟨27, true, (42153/250000)⟩, ⟨279, true, (192761/1000000)⟩, ⟨568, true, (8283/62500)⟩, ⟨37, true, (269523/1000000)⟩, ⟨357, true, (148877/1000000)⟩, ⟨46, true, (8633/62500)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [10, 66, 4], ⟨258, true, (5743/15625)⟩⟩, ⟨.polynomial 36, [38, 9, 16], ⟨347, false, (134463/250000)⟩⟩, ⟨.polynomial 56, [8, 10, 27], ⟨359, true, (55387/125000)⟩⟩, ⟨.polynomial 37, [29, 18, 54], ⟨469, true, (332289/1000000)⟩⟩, ⟨.polynomial 38, [63, 33], ⟨38, true, (27407/250000)⟩⟩, ⟨.polynomial 39, [25], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [54, 73, 81, 8, 23, 49], ⟨78, false, (62083/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 74, 82, 9, 81, 6], ⟨578, true, (36277/250000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (36277/250000)⟩, ⟨78, false, (62083/100000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (27407/250000)⟩, ⟨469, true, (332289/1000000)⟩, ⟨359, true, (55387/125000)⟩, ⟨347, false, (134463/250000)⟩, ⟨258, true, (5743/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 14, 83, 13, 81, 21, 61], ⟨179, true, (95689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [54, 63, 81, 16, 90, 29, 80], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 2, 10, 85, 56, 46], ⟨378, false, (181213/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [54, 3, 11, 86, 54], ⟨578, false, (441621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 64, 84, 24, 89, 70, 69], ⟨456, true, (60431/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [52, 38, 16, 80, 81, 0, 9], ⟨467, true, (64843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [52, 69, 37, 32, 77, 25], ⟨479, true, (27439/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 70, 38, 33, 12, 71, 68], ⟨579, true, (65073/500000)⟩⟩]
def state27 : List Endpoint := [⟨579, true, (65073/500000)⟩, ⟨479, true, (27439/250000)⟩, ⟨467, true, (64843/500000)⟩, ⟨456, true, (60431/500000)⟩, ⟨578, false, (441621/1000000)⟩, ⟨378, false, (181213/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨179, true, (95689/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [14, 2, 77, 80, 81, 39], ⟨136, true, (157951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [15, 3, 78, 81, 80, 25], ⟨369, true, (148387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [55, 14, 0, 82, 55], ⟨469, false, (570383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 4, 27, 37, 33, 41, 92], ⟨17, true, (31329/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [57, 5, 28, 38, 57], ⟨347, false, (134459/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 73, 81, 82, 26, 21], ⟨67, true, (78443/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [11, 74, 82, 83, 100, 31, 43], ⟨69, true, (7481/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [12, 75, 83, 84, 39, 26, 42], ⟨269, true, (286861/1000000)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (286861/1000000)⟩, ⟨69, true, (7481/31250)⟩, ⟨67, true, (78443/500000)⟩, ⟨347, false, (134459/250000)⟩, ⟨17, true, (31329/200000)⟩, ⟨469, false, (570383/1000000)⟩, ⟨369, true, (148387/1000000)⟩, ⟨136, true, (157951/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨269, true, (286861/1000000)⟩, ⟨69, true, (7481/31250)⟩, ⟨67, true, (78443/500000)⟩, ⟨347, false, (134459/250000)⟩, ⟨17, true, (31329/200000)⟩, ⟨469, false, (570383/1000000)⟩, ⟨369, true, (148387/1000000)⟩, ⟨136, true, (157951/1000000)⟩, ⟨579, true, (65073/500000)⟩, ⟨479, true, (27439/250000)⟩, ⟨467, true, (64843/500000)⟩, ⟨456, true, (60431/500000)⟩, ⟨578, false, (441621/1000000)⟩, ⟨378, false, (181213/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨179, true, (95689/1000000)⟩, ⟨78, false, (62083/100000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (27407/250000)⟩, ⟨25, true, (88653/250000)⟩, ⟨37, true, (269523/1000000)⟩, ⟨149, true, (100331/1000000)⟩, ⟨139, true, (2367/20000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 25, 29, 35, 37, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 43, 51, 52, 27, 12], ⟨568, false, (305413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 43, 10, 11, 57, 8, 23], ⟨137, true, (219829/1000000)⟩⟩, ⟨.polynomial 42, [69, 6, 48], ⟨14, true, (68529/200000)⟩⟩, ⟨.polynomial 43, [5, 66, 46], ⟨78, true, (171443/500000)⟩⟩, ⟨.polynomial 0, [67, 5, 45], ⟨89, true, (26587/62500)⟩⟩, ⟨.polynomial 44, [19, 64, 60], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 45, [63, 6, 47], ⟨289, true, (472861/1000000)⟩⟩, ⟨.polynomial 46, [62, 59, 17], ⟨347, true, (157843/500000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (157843/500000)⟩, ⟨289, true, (472861/1000000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨89, true, (26587/62500)⟩, ⟨78, true, (171443/500000)⟩, ⟨14, true, (68529/200000)⟩, ⟨137, true, (219829/1000000)⟩, ⟨568, false, (305413/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [59, 14, 49], ⟨389, true, (334387/1000000)⟩⟩, ⟨.polynomial 49, [81, 74, 28, 27, 47], ⟨28, true, (117989/1000000)⟩⟩, ⟨.polynomial 50, [4, 32, 27, 64, 39], ⟨239, true, (282833/1000000)⟩⟩, ⟨.polynomial 51, [67, 63, 66, 9, 14], ⟨136, true, (79007/500000)⟩⟩, ⟨.polynomial 4, [4, 33, 66, 58, 41], ⟨479, true, (27443/250000)⟩⟩, ⟨.polynomial 6, [84, 69, 10, 30, 45], ⟨13, true, (192931/1000000)⟩⟩, ⟨.polynomial 52, [0, 58, 78, 67, 49], ⟨139, true, (23687/200000)⟩⟩, ⟨.polynomial 54, [35, 58, 11, 67, 28], ⟨67, true, (78573/500000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (78573/500000)⟩, ⟨139, true, (23687/200000)⟩, ⟨13, true, (192931/1000000)⟩, ⟨479, true, (27443/250000)⟩, ⟨136, true, (79007/500000)⟩, ⟨239, true, (282833/1000000)⟩, ⟨28, true, (117989/1000000)⟩, ⟨389, true, (334387/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 10, [70, 60, 1, 63, 42], ⟨149, true, (50171/500000)⟩⟩, ⟨.polynomial 55, [78, 5, 28, 34, 76, 70, 46], ⟨256, true, (71049/500000)⟩⟩, ⟨.polynomial 58, [14, 1, 58, 15, 13, 64, 43], ⟨79, true, (140551/1000000)⟩⟩, ⟨.polynomial 16, [69, 2, 59, 75, 10, 65, 44], ⟨379, true, (164193/1000000)⟩⟩, ⟨.polynomial 17, [92, 31, 90, 79, 39, 75, 53], ⟨46, true, (8669/62500)⟩⟩, ⟨.polynomial 18, [15, 29, 75, 79, 10, 70, 52], ⟨357, true, (37241/250000)⟩⟩, ⟨.polynomial 20, [92, 65, 0, 85, 88, 73, 21], ⟨37, true, (270867/1000000)⟩⟩, ⟨.polynomial 20, [93, 66, 1, 86, 89, 74, 46], ⟨568, true, (132541/1000000)⟩⟩]
def state31 : List Endpoint := [⟨568, true, (132541/1000000)⟩, ⟨37, true, (270867/1000000)⟩, ⟨357, true, (37241/250000)⟩, ⟨46, true, (8669/62500)⟩, ⟨379, true, (164193/1000000)⟩, ⟨79, true, (140551/1000000)⟩, ⟨256, true, (71049/500000)⟩, ⟨149, true, (50171/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [18, 39, 84, 4, 41, 11, 53], ⟨279, true, (96423/500000)⟩⟩, ⟨.polynomial 23, [44, 65, 83, 20, 91, 18, 49], ⟨27, true, (170111/1000000)⟩⟩, ⟨.polynomial 27, [0, 92, 84], ⟨25, true, (356111/1000000)⟩⟩, ⟨.polynomial 30, [11, 90, 70], ⟨78, true, (171573/500000)⟩⟩, ⟨.polynomial 32, [10, 85, 4], ⟨258, true, (367639/1000000)⟩⟩, ⟨.polynomial 36, [57, 9, 16], ⟨347, false, (107561/200000)⟩⟩, ⟨.polynomial 56, [8, 10, 38], ⟨359, true, (443303/1000000)⟩⟩, ⟨.polynomial 37, [41, 18, 73], ⟨469, true, (166229/500000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (166229/500000)⟩, ⟨359, true, (443303/1000000)⟩, ⟨347, false, (107561/200000)⟩, ⟨258, true, (367639/1000000)⟩, ⟨78, true, (171573/500000)⟩, ⟨25, true, (356111/1000000)⟩, ⟨27, true, (170111/1000000)⟩, ⟨279, true, (96423/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [82, 48], ⟨38, true, (54841/500000)⟩⟩, ⟨.polynomial 39, [27], ⟨123, true, (305203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [73, 92, 100, 8, 24, 68], ⟨78, false, (620741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [74, 93, 101, 9, 100, 6], ⟨578, true, (907/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 14, 102, 13, 100, 21, 80], ⟨179, true, (47849/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 82, 100, 16, 109, 31, 99], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [72, 2, 10, 104, 75, 65], ⟨378, false, (362289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [73, 3, 11, 105, 73], ⟨578, false, (440349/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, false, (440349/1000000)⟩, ⟨378, false, (362289/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨179, true, (47849/500000)⟩, ⟨578, true, (907/6250)⟩, ⟨78, false, (620741/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨38, true, (54841/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨578, false, (440349/1000000)⟩, ⟨378, false, (362289/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨179, true, (47849/500000)⟩, ⟨78, false, (620741/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨38, true, (54841/500000)⟩, ⟨469, true, (166229/500000)⟩, ⟨359, true, (443303/1000000)⟩, ⟨347, false, (107561/200000)⟩, ⟨78, true, (171573/500000)⟩, ⟨25, true, (356111/1000000)⟩, ⟨279, true, (96423/500000)⟩, ⟨37, true, (270867/1000000)⟩, ⟨379, true, (164193/1000000)⟩, ⟨79, true, (140551/1000000)⟩, ⟨149, true, (50171/500000)⟩, ⟨67, true, (78573/500000)⟩, ⟨139, true, (23687/200000)⟩, ⟨13, true, (192931/1000000)⟩, ⟨239, true, (282833/1000000)⟩, ⟨347, true, (157843/500000)⟩, ⟨289, true, (472861/1000000)⟩, ⟨89, true, (26587/62500)⟩, ⟨14, true, (68529/200000)⟩, ⟨137, true, (219829/1000000)⟩, ⟨579, true, (65073/500000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 20, 21, 23, 24, 25, 26, 29, 32, 33, 35, 37, 38, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 47, 67, 17, 72, 53, 52], ⟨456, true, (60433/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [35, 27, 13, 63, 64, 0, 8], ⟨467, true, (129711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [35, 52, 27, 23, 60, 18], ⟨479, true, (6861/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 53, 28, 24, 11, 54, 51], ⟨579, true, (16271/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 2, 60, 63, 64, 29], ⟨136, true, (158023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 3, 61, 64, 63, 19], ⟨369, true, (148403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [38, 13, 0, 65, 38], ⟨469, false, (570367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 4, 21, 28, 26, 31, 75], ⟨17, true, (9813/62500)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (9813/62500)⟩, ⟨469, false, (570367/1000000)⟩, ⟨369, true, (148403/1000000)⟩, ⟨136, true, (158023/1000000)⟩, ⟨579, true, (16271/125000)⟩, ⟨479, true, (6861/62500)⟩, ⟨467, true, (129711/1000000)⟩, ⟨456, true, (60433/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [40, 5, 22, 29, 40], ⟨347, false, (537801/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 56, 64, 65, 22, 19], ⟨67, true, (157617/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [11, 57, 65, 66, 83, 25, 33], ⟨69, true, (60169/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [12, 58, 66, 67, 31, 23, 33], ⟨269, true, (11513/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 59, 67, 68, 43, 12], ⟨568, false, (304743/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 59, 10, 11, 73, 8, 31], ⟨137, true, (219901/1000000)⟩⟩, ⟨.polynomial 42, [85, 6, 64], ⟨14, true, (10719/31250)⟩⟩, ⟨.polynomial 43, [5, 82, 62], ⟨78, true, (343617/1000000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (343617/1000000)⟩, ⟨14, true, (10719/31250)⟩, ⟨137, true, (219901/1000000)⟩, ⟨568, false, (304743/1000000)⟩, ⟨269, true, (11513/40000)⟩, ⟨69, true, (60169/250000)⟩, ⟨67, true, (157617/1000000)⟩, ⟨347, false, (537801/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [83, 5, 61], ⟨89, true, (106669/250000)⟩⟩, ⟨.polynomial 44, [19, 80, 76], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 45, [79, 6, 63], ⟨289, true, (18953/40000)⟩⟩, ⟨.polynomial 46, [78, 75, 17], ⟨347, true, (315711/1000000)⟩⟩, ⟨.polynomial 47, [75, 14, 65], ⟨389, true, (334403/1000000)⟩⟩, ⟨.polynomial 49, [97, 90, 32, 27, 63], ⟨28, true, (118199/1000000)⟩⟩, ⟨.polynomial 50, [4, 40, 27, 80, 55], ⟨239, true, (282897/1000000)⟩⟩, ⟨.polynomial 51, [83, 79, 82, 9, 14], ⟨136, true, (158037/1000000)⟩⟩]
def state36 : List Endpoint := [⟨136, true, (158037/1000000)⟩, ⟨239, true, (282897/1000000)⟩, ⟨28, true, (118199/1000000)⟩, ⟨389, true, (334403/1000000)⟩, ⟨347, true, (315711/1000000)⟩, ⟨289, true, (18953/40000)⟩, ⟨234, true, (38151/125000)⟩, ⟨89, true, (106669/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [4, 40, 82, 74, 57], ⟨479, true, (109779/1000000)⟩⟩, ⟨.polynomial 6, [100, 85, 10, 30, 61], ⟨13, true, (96537/500000)⟩⟩, ⟨.polynomial 52, [0, 74, 94, 83, 65], ⟨139, true, (14807/125000)⟩⟩, ⟨.polynomial 54, [40, 74, 11, 83, 28], ⟨67, true, (78869/500000)⟩⟩, ⟨.polynomial 10, [86, 76, 1, 79, 58], ⟨149, true, (12543/125000)⟩⟩, ⟨.polynomial 55, [94, 5, 28, 34, 92, 86, 62], ⟨256, true, (14211/100000)⟩⟩, ⟨.polynomial 58, [14, 1, 74, 15, 13, 80, 59], ⟨79, true, (35213/250000)⟩⟩, ⟨.polynomial 16, [85, 2, 75, 91, 10, 81, 60], ⟨379, true, (32839/200000)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (32839/200000)⟩, ⟨79, true, (35213/250000)⟩, ⟨256, true, (14211/100000)⟩, ⟨149, true, (12543/125000)⟩, ⟨67, true, (78869/500000)⟩, ⟨139, true, (14807/125000)⟩, ⟨13, true, (96537/500000)⟩, ⟨479, true, (109779/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨379, true, (32839/200000)⟩, ⟨79, true, (35213/250000)⟩, ⟨256, true, (14211/100000)⟩, ⟨149, true, (12543/125000)⟩, ⟨67, true, (78869/500000)⟩, ⟨139, true, (14807/125000)⟩, ⟨13, true, (96537/500000)⟩, ⟨479, true, (109779/1000000)⟩, ⟨239, true, (282897/1000000)⟩, ⟨28, true, (118199/1000000)⟩, ⟨347, true, (315711/1000000)⟩, ⟨289, true, (18953/40000)⟩, ⟨234, true, (38151/125000)⟩, ⟨89, true, (106669/250000)⟩, ⟨14, true, (10719/31250)⟩, ⟨137, true, (219901/1000000)⟩, ⟨568, false, (304743/1000000)⟩, ⟨579, true, (16271/125000)⟩, ⟨467, true, (129711/1000000)⟩, ⟨456, true, (60433/500000)⟩, ⟨179, true, (47849/500000)⟩, ⟨78, false, (620741/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨25, true, (356111/1000000)⟩, ⟨37, false, (624157/1000000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (352431/1000000)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (44648450331/100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨35, true, (647569/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 28, 30, 31, 35, 36, 37, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 17, [72, 19, 70, 60, 23, 56, 34], ⟨46, true, (13889/100000)⟩⟩, ⟨.polynomial 18, [13, 18, 56, 60, 9, 51, 33], ⟨357, true, (148979/1000000)⟩⟩, ⟨.polynomial 20, [72, 46, 0, 65, 68, 54, 18], ⟨37, true, (271467/1000000)⟩⟩, ⟨.polynomial 20, [73, 47, 1, 66, 69, 55, 27], ⟨568, true, (132543/1000000)⟩⟩, ⟨.polynomial 22, [16, 24, 65, 4, 26, 11, 34], ⟨279, true, (192859/1000000)⟩⟩, ⟨.polynomial 23, [28, 46, 64, 18, 71, 16, 30], ⟨27, true, (8531/50000)⟩⟩, ⟨.polynomial 27, [0, 72, 65], ⟨25, true, (17831/50000)⟩⟩, ⟨.polynomial 30, [11, 70, 51], ⟨78, true, (171869/500000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (171869/500000)⟩, ⟨25, true, (17831/50000)⟩, ⟨27, true, (8531/50000)⟩, ⟨279, true, (192859/1000000)⟩, ⟨568, true, (132543/1000000)⟩, ⟨37, true, (271467/1000000)⟩, ⟨357, true, (148979/1000000)⟩, ⟨46, true, (13889/100000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [10, 66, 4], ⟨258, true, (367653/1000000)⟩⟩, ⟨.polynomial 36, [38, 9, 16], ⟨347, false, (134449/250000)⟩⟩, ⟨.polynomial 56, [8, 10, 27], ⟨359, true, (221671/500000)⟩⟩, ⟨.polynomial 37, [29, 18, 54], ⟨469, true, (33249/100000)⟩⟩, ⟨.polynomial 38, [63, 33], ⟨38, true, (109707/1000000)⟩⟩, ⟨.polynomial 39, [25], ⟨123, true, (38151/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [54, 73, 80, 8, 23, 49], ⟨78, false, (620713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 74, 81, 9, 80, 6], ⟨578, true, (72561/500000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (72561/500000)⟩, ⟨78, false, (620713/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨38, true, (109707/1000000)⟩, ⟨469, true, (33249/100000)⟩, ⟨359, true, (221671/500000)⟩, ⟨347, false, (134449/250000)⟩, ⟨258, true, (367653/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 14, 82, 13, 80, 21, 61], ⟨179, true, (957/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [54, 63, 80, 16, 89, 29, 79], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 2, 10, 84, 56, 46], ⟨378, false, (181113/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 63, 82, 23, 87, 69, 68], ⟨456, true, (120867/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [51, 37, 15, 79, 80, 0, 8], ⟨467, true, (32429/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [51, 68, 36, 31, 76, 24], ⟨479, true, (5489/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 69, 37, 32, 11, 70, 67], ⟨579, true, (32543/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [13, 2, 76, 79, 78, 23], ⟨369, true, (29681/200000)⟩⟩]
def state40 : List Endpoint := [⟨369, true, (29681/200000)⟩, ⟨579, true, (32543/250000)⟩, ⟨479, true, (5489/50000)⟩, ⟨467, true, (32429/250000)⟩, ⟨456, true, (120867/1000000)⟩, ⟨378, false, (181113/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (957/10000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨369, true, (29681/200000)⟩, ⟨579, true, (32543/250000)⟩, ⟨479, true, (5489/50000)⟩, ⟨467, true, (32429/250000)⟩, ⟨378, false, (181113/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (957/10000)⟩, ⟨123, true, (38151/125000)⟩, ⟨38, true, (109707/1000000)⟩, ⟨78, true, (171869/500000)⟩, ⟨25, true, (17831/50000)⟩, ⟨279, true, (192859/1000000)⟩, ⟨37, true, (271467/1000000)⟩, ⟨379, true, (32839/200000)⟩, ⟨79, true, (35213/250000)⟩, ⟨13, true, (96537/500000)⟩, ⟨239, true, (282897/1000000)⟩, ⟨347, true, (315711/1000000)⟩, ⟨289, true, (18953/40000)⟩, ⟨89, true, (106669/250000)⟩, ⟨14, true, (10719/31250)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (647569/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (61685328298729/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 10, 11, 16, 17, 19, 21, 24, 25, 30, 32, 34, 35, 37, 38, 49, 50, 51, 53, 54, 55, 57, 59, 60, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [24, 2, 13, 17, 15, 20, 53], ⟨17, true, (78551/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [5, 36, 43, 44, 13, 10], ⟨67, true, (157951/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [6, 37, 44, 45, 60, 16, 21], ⟨69, true, (24117/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [7, 38, 45, 46, 19, 14, 21], ⟨269, true, (18007/62500)⟩⟩, ⟨.polynomial 42, [60, 3, 41], ⟨14, true, (171551/500000)⟩⟩, ⟨.polynomial 43, [3, 57, 40], ⟨78, true, (343951/1000000)⟩⟩, ⟨.polynomial 0, [58, 3, 39], ⟨89, true, (42717/100000)⟩⟩, ⟨.polynomial 44, [12, 57, 53], ⟨234, true, (305209/1000000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (305209/1000000)⟩, ⟨89, true, (42717/100000)⟩, ⟨78, true, (343951/1000000)⟩, ⟨14, true, (171551/500000)⟩, ⟨269, true, (18007/62500)⟩, ⟨69, true, (24117/100000)⟩, ⟨67, true, (157951/1000000)⟩, ⟨17, true, (78551/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [56, 4, 41], ⟨289, true, (7408/15625)⟩⟩, ⟨.polynomial 47, [51, 9, 42], ⟨389, true, (66881/200000)⟩⟩, ⟨.polynomial 60, [13, 12, 44], ⟨469, true, (20781/62500)⟩⟩, ⟨.polynomial 49, [71, 65, 21, 19, 41], ⟨28, true, (118273/1000000)⟩⟩, ⟨.polynomial 6, [71, 59, 7, 19, 39], ⟨13, true, (193109/1000000)⟩⟩, ⟨.polynomial 52, [0, 49, 66, 57, 42], ⟨139, true, (118461/1000000)⟩⟩, ⟨.polynomial 54, [26, 49, 8, 57, 18], ⟨67, true, (31601/200000)⟩⟩, ⟨.polynomial 10, [60, 51, 1, 53, 38], ⟨149, true, (20069/200000)⟩⟩]
def state42 : List Endpoint := [⟨149, true, (20069/200000)⟩, ⟨67, true, (31601/200000)⟩, ⟨139, true, (118461/1000000)⟩, ⟨13, true, (193109/1000000)⟩, ⟨28, true, (118273/1000000)⟩, ⟨469, true, (20781/62500)⟩, ⟨389, true, (66881/200000)⟩, ⟨289, true, (7408/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨149, true, (20069/200000)⟩, ⟨67, true, (31601/200000)⟩, ⟨139, true, (118461/1000000)⟩, ⟨28, true, (118273/1000000)⟩, ⟨469, true, (20781/62500)⟩, ⟨389, true, (66881/200000)⟩, ⟨289, true, (7408/15625)⟩, ⟨234, true, (305209/1000000)⟩, ⟨89, true, (42717/100000)⟩, ⟨579, true, (32543/250000)⟩, ⟨479, true, (5489/50000)⟩, ⟨467, true, (32429/250000)⟩, ⟨179, true, (957/10000)⟩, ⟨123, true, (38151/125000)⟩, ⟨25, true, (17831/50000)⟩, ⟨589, false, (43152018773/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51142265611/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨25, false, (42691785915249/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (647569/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 4, 5, 6, 7, 8, 9, 17, 18, 19, 22, 23, 26, 37, 38, 40, 41, 42, 44, 47, 48, 50, 51, 52, 53, 55, 56, 57, 59, 61, 62, 63, 65, 66, 67, 68, 70, 71, 73] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 16, [29, 0, 22, 33, 5, 26, 16], ⟨379, true, (41049/250000)⟩⟩, ⟨.polynomial 61, [34, 24, 1, 31, 3, 12, 18], ⟨167, true, (109933/1000000)⟩⟩, ⟨.polynomial 22, [9, 14, 38, 1, 15, 12, 20], ⟨279, true, (96431/500000)⟩⟩, ⟨.polynomial 23, [17, 25, 37, 11, 42, 9, 18], ⟨27, true, (34159/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [25, 38, 43, 0, 7, 24], ⟨78, false, (620703/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [0, 29, 42, 6, 45, 33, 32], ⟨456, true, (30217/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [25, 15, 3, 40, 41, 0, 10], ⟨467, true, (129717/1000000)⟩⟩, ⟨.polynomial 46, [39, 37, 0], ⟨347, true, (315717/1000000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (315717/1000000)⟩, ⟨467, true, (129717/1000000)⟩, ⟨456, true, (30217/250000)⟩, ⟨78, false, (620703/1000000)⟩, ⟨27, true, (34159/200000)⟩, ⟨279, true, (96431/500000)⟩, ⟨167, true, (109933/1000000)⟩, ⟨379, true, (41049/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨347, true, (315717/1000000)⟩, ⟨467, true, (129717/1000000)⟩, ⟨167, true, (109933/1000000)⟩, ⟨379, true, (41049/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨58, true, (347/500)⟩]
theorem retainChecked44 : references state43 [0, 1, 6, 7, 33, 34, 37, 38, 39, 40, 46] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [5, 1, 2], ⟨146, true, (6653/20000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (6653/20000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-315717/1000000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-41049/250000),[])]
def factor7 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-6653/20000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (315717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((315717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (41049/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((41049/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (6653/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((6653/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(514469/1000000)), ((31/251),(470329/1000000)), ((328171/500000),(220/251)), ((328171/500000),(220/251)), ((328171/500000),(220/251)), ((328171/500000),(220/251)), ((9989/20000),(847023/1000000)), ((43301/200000),(108769/200000)), ((343333/1000000),(156673/250000)), ((525199/1000000),(156699/200000)), ((850321/1000000),1), ((31/251),(402319/1000000)), ((31/251),(32111/125000)), ((809323/1000000),1)]

def box0 : Box := [((31/251),(129269/250000)), ((31/251),(470329/1000000)), ((647569/1000000),(220/251)), ((65177/100000),(220/251)), ((647569/1000000),(220/251)), ((647569/1000000),(220/251)), ((122473/250000),(847229/1000000)), ((43301/200000),(545311/1000000)), ((340841/1000000),(156673/250000)), ((64829/125000),(156699/200000)), ((421827/500000),1), ((31/251),(10133/25000)), ((31/251),(25787/100000)), ((401667/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(10133/25000)⟩, ⟨1,3,true,(65177/100000)⟩, ⟨1,12,false,(25787/100000)⟩, ⟨2,13,true,(401667/500000)⟩, ⟨3,10,true,(421827/500000)⟩, ⟨4,8,false,(156673/250000)⟩, ⟨5,6,true,(122473/250000)⟩, ⟨6,8,true,(340841/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(64481/125000)), ((31/251),(470329/1000000)), ((65177/100000),(220/251)), ((32727/50000),(220/251)), ((65177/100000),(220/251)), ((65177/100000),(220/251)), ((122473/250000),(847229/1000000)), ((43301/200000),(108769/200000)), ((340841/1000000),(156673/250000)), ((130437/250000),(156699/200000)), ((421827/500000),1), ((31/251),(25219/62500)), ((31/251),(25787/100000)), ((401667/500000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(108769/200000)⟩, ⟨8,5,true,(65177/100000)⟩, ⟨9,0,false,(64481/125000)⟩, ⟨10,4,true,(65177/100000)⟩, ⟨11,9,true,(130437/250000)⟩, ⟨12,2,true,(65177/100000)⟩, ⟨0,11,false,(25219/62500)⟩, ⟨1,3,true,(32727/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(257509/500000)), ((31/251),(470329/1000000)), ((65177/100000),(220/251)), ((32727/50000),(220/251)), ((65177/100000),(220/251)), ((32727/50000),(220/251)), ((248201/500000),(847023/1000000)), ((43301/200000),(108769/200000)), ((68467/200000),(156673/250000)), ((130437/250000),(156699/200000)), ((105967/125000),1), ((31/251),(25219/62500)), ((31/251),(128639/500000)), ((806943/1000000),1)]
def cutGroup2 : List Cut := [⟨1,12,false,(128639/500000)⟩, ⟨2,13,true,(806943/1000000)⟩, ⟨13,6,false,(847023/1000000)⟩, ⟨3,10,true,(105967/125000)⟩, ⟨5,6,true,(248201/500000)⟩, ⟨6,8,true,(68467/200000)⟩, ⟨8,5,true,(32727/50000)⟩, ⟨9,0,false,(257509/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(257509/500000)), ((31/251),(470329/1000000)), ((32727/50000),(220/251)), ((328171/500000),(220/251)), ((32727/50000),(220/251)), ((32727/50000),(220/251)), ((248201/500000),(847023/1000000)), ((43301/200000),(108769/200000)), ((68467/200000),(156673/250000)), ((523811/1000000),(156699/200000)), ((850321/1000000),1), ((31/251),(402319/1000000)), ((31/251),(32111/125000)), ((809323/1000000),1)]
def cutGroup3 : List Cut := [⟨10,4,true,(32727/50000)⟩, ⟨11,9,true,(523811/1000000)⟩, ⟨12,2,true,(32727/50000)⟩, ⟨0,11,false,(402319/1000000)⟩, ⟨1,3,true,(328171/500000)⟩, ⟨1,12,false,(32111/125000)⟩, ⟨2,13,true,(809323/1000000)⟩, ⟨3,10,true,(850321/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨5,6,true,(9989/20000)⟩, ⟨6,8,true,(343333/1000000)⟩, ⟨8,5,true,(328171/500000)⟩, ⟨9,0,false,(514469/1000000)⟩, ⟨10,4,true,(328171/500000)⟩, ⟨11,9,true,(525199/1000000)⟩, ⟨12,2,true,(328171/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact coordinate_bounds p hbox hs hstate44


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmmpmmp
