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

/-! The scalar contradiction of the CR/FS route Rppmmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmpmmm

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

def facts : List SFact := [Bracket.fact (7,1,8) true, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨379, false, (21342826513527/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨256, false, (78098964399927/125500000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (142785194616421/251000000000000)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51358157237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨34, false, (52479757263/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (65591718055397/251000000000000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨249, true, (53330403339/100000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (619823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨24, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51358157237/63001000000))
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
    cap_seed hs (4,5,9) true (39561461/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((39561461/125500000))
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
    cap_seed hs (3,7,9) true (21342826513527/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((21342826513527/50200000000000))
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
    cap_seed hs (2,5,8) false (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (78098964399927/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((78098964399927/125500000000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (142785194616421/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((142785194616421/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (20123019/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((20123019/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (142785194616421/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((142785194616421/251000000000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (65591718055397/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-65591718055397/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (26887709272497/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-26887709272497/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11642842763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11642842763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(1,[235, 578]), (-1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(1,[256, 578]), (-1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (-1,[268, 578]), (1,[278, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,8)
def clause : Clause := [[(1,[235]), (-1,[258]), (-1,[238]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,3,7,8,9⟩
def clause : Clause := [[(-1,[347, 489]), (-1,[348, 479]), (1,[349, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (1,[267, 378]), (-1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportQuad (3,4,5,7) [6] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportQuad (3,7,5,4) [6] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (3,4,5,7) [6] true 0 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (3,7,5,4) [6] false 0 (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 61, 49], ⟨237, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [11, 62, 33], ⟨278, false, (157299/250000)⟩⟩, ⟨.polynomial 1, [12, 63, 58], ⟨578, false, (110799/250000)⟩⟩, ⟨.polynomial 2, [85, 63, 83, 70, 19], ⟨28, true, (108539/1000000)⟩⟩, ⟨.polynomial 3, [86, 55, 80, 73, 27], ⟨239, true, (149239/1000000)⟩⟩, ⟨.polynomial 4, [86, 45, 79, 71, 26], ⟨247, true, (99377/1000000)⟩⟩, ⟨.polynomial 5, [59, 45, 57, 46, 14], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [87, 39, 79, 68, 17], ⟨57, true, (3133/31250)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (3133/31250)⟩, ⟨479, true, (103239/1000000)⟩, ⟨247, true, (99377/1000000)⟩, ⟨239, true, (149239/1000000)⟩, ⟨28, true, (108539/1000000)⟩, ⟨578, false, (110799/250000)⟩, ⟨278, false, (157299/250000)⟩, ⟨237, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [81, 39, 80, 43, 8], ⟨59, true, (55501/500000)⟩⟩, ⟨.polynomial 8, [25, 6, 70, 57, 69], ⟨357, false, (117101/250000)⟩⟩, ⟨.polynomial 9, [71, 43, 70, 44, 21], ⟨578, true, (117613/1000000)⟩⟩, ⟨.polynomial 10, [64, 35, 56, 4, 15], ⟨478, true, (128777/1000000)⟩⟩, ⟨.polynomial 11, [79, 42, 71, 57, 10], ⟨138, true, (64811/500000)⟩⟩, ⟨.polynomial 12, [73, 40, 70, 2, 11], ⟨568, true, (59981/500000)⟩⟩, ⟨.polynomial 13, [90, 53, 85, 65, 34], ⟨139, true, (20723/200000)⟩⟩, ⟨.polynomial 14, [66, 50, 0, 56, 20], ⟨149, true, (98511/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨568, true, (59981/500000)⟩, ⟨138, true, (64811/500000)⟩, ⟨478, true, (128777/1000000)⟩, ⟨578, true, (117613/1000000)⟩, ⟨357, false, (117101/250000)⟩, ⟨59, true, (55501/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [40, 82, 44, 10, 45, 80, 28], ⟨178, true, (105913/1000000)⟩⟩, ⟨.polynomial 16, [92, 78, 57, 97, 91, 79, 31], ⟨17, true, (146307/1000000)⟩⟩, ⟨.polynomial 17, [1, 86, 63, 80, 5, 79, 28], ⟨137, true, (198591/1000000)⟩⟩, ⟨.polynomial 18, [64, 3, 43, 74, 63, 59, 20], ⟨379, true, (156673/1000000)⟩⟩, ⟨.polynomial 19, [97, 46, 11, 67, 96, 54, 25], ⟨67, true, (116723/1000000)⟩⟩, ⟨.polynomial 20, [90, 47, 84, 68, 16, 59, 28], ⟨267, true, (21939/200000)⟩⟩, ⟨.polynomial 21, [77, 46, 6, 67, 7, 10, 29], ⟨178, true, (129257/1000000)⟩⟩, ⟨.polynomial 22, [77, 47, 70, 59, 76, 48, 26], ⟨467, true, (51173/500000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (51173/500000)⟩, ⟨178, true, (129257/1000000)⟩, ⟨267, true, (21939/200000)⟩, ⟨67, true, (116723/1000000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨137, true, (198591/1000000)⟩, ⟨17, true, (146307/1000000)⟩, ⟨178, true, (105913/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨467, true, (51173/500000)⟩, ⟨178, true, (129257/1000000)⟩, ⟨267, true, (21939/200000)⟩, ⟨67, true, (116723/1000000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨137, true, (198591/1000000)⟩, ⟨17, true, (146307/1000000)⟩, ⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨568, true, (59981/500000)⟩, ⟨478, true, (128777/1000000)⟩, ⟨578, true, (117613/1000000)⟩, ⟨357, false, (117101/250000)⟩, ⟨57, true, (3133/31250)⟩, ⟨479, true, (103239/1000000)⟩, ⟨28, true, (108539/1000000)⟩, ⟨237, false, (566989/1000000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (142785194616421/251000000000000)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 20, 23, 24, 26, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50, 51, 58, 59, 61, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82, 84, 85, 86, 89, 91, 93, 94, 95, 96, 98, 101, 102, 103, 104, 106] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [64, 6, 40], ⟨14, true, (332307/1000000)⟩⟩, ⟨.polynomial 24, [14, 4, 38], ⟨56, true, (309979/1000000)⟩⟩, ⟨.polynomial 25, [15, 32, 13], ⟨78, false, (329313/500000)⟩⟩, ⟨.polynomial 26, [6, 64, 39], ⟨78, true, (302723/1000000)⟩⟩, ⟨.polynomial 27, [63, 59, 24], ⟨235, true, (406823/1000000)⟩⟩, ⟨.polynomial 28, [61, 7, 42], ⟨256, true, (59139/200000)⟩⟩, ⟨.polynomial 29, [8, 59, 42], ⟨278, true, (59139/200000)⟩⟩, ⟨.polynomial 30, [30, 56, 48], ⟨359, true, (406823/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (406823/1000000)⟩, ⟨278, true, (59139/200000)⟩, ⟨256, true, (59139/200000)⟩, ⟨235, true, (406823/1000000)⟩, ⟨78, true, (302723/1000000)⟩, ⟨78, false, (329313/500000)⟩, ⟨56, true, (309979/1000000)⟩, ⟨14, true, (332307/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [59, 54, 8], ⟨347, true, (144173/500000)⟩⟩, ⟨.polynomial 32, [9, 23, 44], ⟨469, true, (59717/200000)⟩⟩, ⟨.polynomial 33, [20, 24, 43], ⟨489, true, (40627/125000)⟩⟩, ⟨.polynomial 34, [55, 8], ⟨38, true, (49687/500000)⟩⟩, ⟨.polynomial 35, [11, 44], ⟨15, true, (147519/1000000)⟩⟩, ⟨.polynomial 36, [57, 25], ⟨358, true, (151253/1000000)⟩⟩, ⟨.polynomial 37, [74], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 38, [2], ⟨13, true, (147519/1000000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (147519/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (151253/1000000)⟩, ⟨15, true, (147519/1000000)⟩, ⟨38, true, (49687/500000)⟩, ⟨489, true, (40627/125000)⟩, ⟨469, true, (59717/200000)⟩, ⟨347, true, (144173/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [68], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [49, 60, 30, 81, 83, 75, 11], ⟨267, true, (126137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 27, 79, 16, 87, 13, 77], ⟨236, true, (63149/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [49, 28, 80, 17, 87, 43], ⟨256, false, (118367/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [50, 31, 16, 33, 85, 8], ⟨37, true, (1409/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 32, 17, 34, 90, 16, 80], ⟨237, true, (50347/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [50, 69, 78, 0, 49, 42], ⟨378, false, (2607/8000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [3, 60, 5, 79, 78, 32], ⟨578, true, (3997/31250)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (3997/31250)⟩, ⟨378, false, (2607/8000)⟩, ⟨237, true, (50347/250000)⟩, ⟨37, true, (1409/6250)⟩, ⟨256, false, (118367/200000)⟩, ⟨236, true, (63149/500000)⟩, ⟨267, true, (126137/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [48, 0, 17, 80, 92, 87], ⟨57, true, (108169/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,8, true⟩, [49, 1, 18, 81, 40, 55], ⟨78, false, (12439/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [50, 2, 19, 82, 50], ⟨278, false, (148573/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [51, 3, 20, 83, 56, 50, 77], ⟨347, false, (472591/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [52, 4, 21, 84, 56, 14], ⟨357, false, (3767/10000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [2, 65, 82, 11, 84, 5], ⟨568, true, (64309/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [52, 70, 35, 21, 79, 37], ⟨479, true, (26511/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 71, 36, 22, 23, 72, 69], ⟨579, true, (63149/500000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (63149/500000)⟩, ⟨479, true, (26511/250000)⟩, ⟨568, true, (64309/500000)⟩, ⟨357, false, (3767/10000)⟩, ⟨347, false, (472591/1000000)⟩, ⟨278, false, (148573/250000)⟩, ⟨78, false, (12439/20000)⟩, ⟨57, true, (108169/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [4, 32, 78, 83, 16, 31, 38], ⟨16, true, (183171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [5, 33, 79, 84, 85, 38], ⟨136, true, (3513/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [6, 34, 80, 85, 83, 38], ⟨369, true, (167401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [56, 25, 0, 86, 56], ⟨469, false, (110959/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [57, 26, 1, 87, 55, 54], ⟨569, false, (72149/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [14, 73, 82, 83, 102, 12, 100], ⟨56, true, (3371/8000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [15, 74, 83, 84, 17, 34], ⟨67, true, (15073/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, true⟩, [16, 75, 84, 85, 55, 66], ⟨236, false, (41861/125000)⟩⟩]
def state7 : List Endpoint := [⟨236, false, (41861/125000)⟩, ⟨67, true, (15073/100000)⟩, ⟨56, true, (3371/8000)⟩, ⟨569, false, (72149/125000)⟩, ⟨469, false, (110959/200000)⟩, ⟨369, true, (167401/1000000)⟩, ⟨136, true, (3513/20000)⟩, ⟨16, true, (183171/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [17, 76, 85, 86, 18, 33], ⟨267, true, (7093/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [18, 77, 86, 87, 32, 51], ⟨467, true, (372/3125)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [19, 78, 87, 88, 91, 11, 31], ⟨469, true, (336329/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 78, 12, 1, 42, 10, 105], ⟨17, true, (3007/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 79, 13, 2, 96, 10, 52], ⟨137, true, (216349/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [8, 80, 13, 82, 87, 84, 34], ⟨478, true, (130383/1000000)⟩⟩, ⟨.polynomial 40, [110, 2, 86], ⟨14, true, (6727/20000)⟩⟩, ⟨.polynomial 41, [8, 108, 83], ⟨78, true, (33673/100000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (33673/100000)⟩, ⟨14, true, (6727/20000)⟩, ⟨478, true, (130383/1000000)⟩, ⟨137, true, (216349/1000000)⟩, ⟨17, true, (3007/20000)⟩, ⟨469, true, (336329/1000000)⟩, ⟨467, true, (372/3125)⟩, ⟨267, true, (7093/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨78, true, (33673/100000)⟩, ⟨14, true, (6727/20000)⟩, ⟨478, true, (130383/1000000)⟩, ⟨137, true, (216349/1000000)⟩, ⟨469, true, (336329/1000000)⟩, ⟨467, true, (372/3125)⟩, ⟨267, true, (7093/50000)⟩, ⟨236, false, (41861/125000)⟩, ⟨56, true, (3371/8000)⟩, ⟨369, true, (167401/1000000)⟩, ⟨579, true, (63149/500000)⟩, ⟨479, true, (26511/250000)⟩, ⟨568, true, (64309/500000)⟩, ⟨357, false, (3767/10000)⟩, ⟨278, false, (148573/250000)⟩, ⟨78, false, (12439/20000)⟩, ⟨57, true, (108169/1000000)⟩, ⟨578, true, (3997/31250)⟩, ⟨378, false, (2607/8000)⟩, ⟨237, true, (50347/250000)⟩, ⟨256, false, (118367/200000)⟩, ⟨236, true, (63149/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (49687/500000)⟩, ⟨235, true, (406823/1000000)⟩, ⟨178, true, (129257/1000000)⟩, ⟨149, true, (98511/1000000)⟩, ⟨237, false, (566989/1000000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (142785194616421/251000000000000)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 10, 13, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 36, 43, 49, 55, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [21, 65, 58], ⟨234, true, (156149/500000)⟩⟩, ⟨.polynomial 43, [7, 61, 47], ⟨278, true, (16393/50000)⟩⟩, ⟨.polynomial 44, [60, 55, 7], ⟨347, true, (3813/12500)⟩⟩, ⟨.polynomial 45, [35, 0, 14], ⟨379, false, (25257/62500)⟩⟩, ⟨.polynomial 46, [56, 13, 48], ⟨389, true, (353401/1000000)⟩⟩, ⟨.polynomial 47, [7, 16, 48], ⟨489, true, (329427/1000000)⟩⟩, ⟨.polynomial 48, [53, 16, 51], ⟨569, true, (156149/500000)⟩⟩, ⟨.polynomial 49, [24, 17, 50], ⟨589, true, (173601/500000)⟩⟩]
def state9 : List Endpoint := [⟨589, true, (173601/500000)⟩, ⟨569, true, (156149/500000)⟩, ⟨489, true, (329427/1000000)⟩, ⟨389, true, (353401/1000000)⟩, ⟨379, false, (25257/62500)⟩, ⟨347, true, (3813/12500)⟩, ⟨278, true, (16393/50000)⟩, ⟨234, true, (156149/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [79, 8, 32, 24, 49], ⟨37, true, (125193/500000)⟩⟩, ⟨.polynomial 51, [32, 60, 75, 12, 37], ⟨138, true, (86387/500000)⟩⟩, ⟨.polynomial 5, [7, 37, 66, 59, 43], ⟨479, true, (1349/12500)⟩⟩, ⟨.polynomial 52, [8, 5, 68, 0, 43], ⟨478, true, (6779/50000)⟩⟩, ⟨.polynomial 53, [76, 4, 74, 60, 41], ⟨259, true, (262799/1000000)⟩⟩, ⟨.polynomial 9, [76, 25, 75, 60, 33], ⟨578, true, (8079/62500)⟩⟩, ⟨.polynomial 54, [86, 73, 15, 37, 50], ⟨13, true, (180701/1000000)⟩⟩, ⟨.polynomial 55, [0, 63, 83, 70, 57], ⟨139, true, (56401/500000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (56401/500000)⟩, ⟨13, true, (180701/1000000)⟩, ⟨578, true, (8079/62500)⟩, ⟨259, true, (262799/1000000)⟩, ⟨478, true, (6779/50000)⟩, ⟨479, true, (1349/12500)⟩, ⟨138, true, (86387/500000)⟩, ⟨37, true, (125193/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [7, 62, 16, 69, 34], ⟨67, true, (83777/500000)⟩⟩, ⟨.polynomial 57, [36, 63, 15, 70, 35], ⟨267, true, (151039/1000000)⟩⟩, ⟨.polynomial 58, [15, 64, 71, 6, 36], ⟨467, true, (62873/500000)⟩⟩, ⟨.polynomial 10, [16, 62, 70, 8, 15], ⟨478, true, (36177/250000)⟩⟩, ⟨.polynomial 12, [82, 66, 80, 6, 34], ⟨568, true, (128831/1000000)⟩⟩, ⟨.polynomial 14, [77, 69, 5, 71, 51], ⟨149, true, (49823/500000)⟩⟩, ⟨.polynomial 16, [23, 85, 71, 95, 92, 86, 59], ⟨17, true, (155683/1000000)⟩⟩, ⟨.polynomial 17, [49, 48, 74, 87, 13, 86, 58], ⟨137, true, (231771/1000000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (231771/1000000)⟩, ⟨17, true, (155683/1000000)⟩, ⟨149, true, (49823/500000)⟩, ⟨568, true, (128831/1000000)⟩, ⟨478, true, (36177/250000)⟩, ⟨467, true, (62873/500000)⟩, ⟨267, true, (151039/1000000)⟩, ⟨67, true, (83777/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [75, 11, 67, 49, 19, 87, 59], ⟨379, true, (176671/1000000)⟩⟩, ⟨.polynomial 60, [84, 70, 3, 78, 9, 6, 57], ⟨167, true, (107941/1000000)⟩⟩, ⟨.polynomial 21, [85, 69, 4, 77, 10, 6, 58], ⟨178, true, (133301/1000000)⟩⟩, ⟨.polynomial 23, [97, 4, 76], ⟨14, true, (341683/1000000)⟩⟩, ⟨.polynomial 26, [11, 95, 74], ⟨78, true, (176777/500000)⟩⟩, ⟨.polynomial 29, [11, 89, 75], ⟨278, true, (337039/1000000)⟩⟩, ⟨.polynomial 31, [88, 83, 11], ⟨347, true, (155873/500000)⟩⟩, ⟨.polynomial 33, [11, 20, 74], ⟨489, true, (86407/250000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (86407/250000)⟩, ⟨347, true, (155873/500000)⟩, ⟨278, true, (337039/1000000)⟩, ⟨78, true, (176777/500000)⟩, ⟨14, true, (341683/1000000)⟩, ⟨178, true, (133301/1000000)⟩, ⟨167, true, (107941/1000000)⟩, ⟨379, true, (176671/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨489, true, (86407/250000)⟩, ⟨347, true, (155873/500000)⟩, ⟨278, true, (337039/1000000)⟩, ⟨78, true, (176777/500000)⟩, ⟨14, true, (341683/1000000)⟩, ⟨178, true, (133301/1000000)⟩, ⟨167, true, (107941/1000000)⟩, ⟨379, true, (176671/1000000)⟩, ⟨137, true, (231771/1000000)⟩, ⟨149, true, (49823/500000)⟩, ⟨568, true, (128831/1000000)⟩, ⟨478, true, (36177/250000)⟩, ⟨467, true, (62873/500000)⟩, ⟨267, true, (151039/1000000)⟩, ⟨139, true, (56401/500000)⟩, ⟨13, true, (180701/1000000)⟩, ⟨578, true, (8079/62500)⟩, ⟨569, true, (156149/500000)⟩, ⟨234, true, (156149/500000)⟩, ⟨469, true, (336329/1000000)⟩, ⟨236, false, (41861/125000)⟩, ⟨56, true, (3371/8000)⟩, ⟨357, false, (3767/10000)⟩, ⟨78, false, (12439/20000)⟩, ⟨57, true, (108169/1000000)⟩, ⟨378, false, (2607/8000)⟩, ⟨145, false, (153/500)⟩, ⟨235, true, (406823/1000000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 25, 31, 36, 39, 40, 45, 47, 48, 50, 54, 57, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [49, 23], ⟨38, true, (109377/1000000)⟩⟩, ⟨.polynomial 36, [50, 23], ⟨358, true, (176263/1000000)⟩⟩, ⟨.polynomial 37, [20], ⟨123, true, (156149/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [42, 13, 68, 24, 74, 37], ⟨256, false, (145429/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [43, 20, 7, 28, 73, 3], ⟨37, true, (131759/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [44, 21, 8, 29, 77, 32, 69], ⟨237, true, (219587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [43, 58, 67, 0, 65, 20, 52], ⟨179, true, (19089/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [3, 52, 20, 68, 44, 27], ⟨237, false, (113153/200000)⟩⟩]
def state13 : List Endpoint := [⟨237, false, (113153/200000)⟩, ⟨179, true, (19089/200000)⟩, ⟨237, true, (219587/1000000)⟩, ⟨37, true, (131759/500000)⟩, ⟨256, false, (145429/250000)⟩, ⟨123, true, (156149/500000)⟩, ⟨358, true, (176263/1000000)⟩, ⟨38, true, (109377/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [4, 53, 21, 69, 68, 18], ⟨578, true, (131547/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [43, 0, 11, 70, 80, 76], ⟨57, true, (21799/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [44, 1, 12, 71, 44], ⟨278, false, (590649/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [45, 2, 13, 72, 49, 44, 66], ⟨347, false, (573/1250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [46, 3, 14, 73, 49, 10], ⟨357, false, (335657/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [47, 4, 15, 74, 47], ⟨578, false, (385157/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [3, 58, 72, 27, 74, 5], ⟨568, true, (25997/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [47, 62, 23, 16, 69, 24], ⟨479, true, (54539/500000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (54539/500000)⟩, ⟨568, true, (25997/200000)⟩, ⟨578, false, (385157/1000000)⟩, ⟨357, false, (335657/1000000)⟩, ⟨347, false, (573/1250)⟩, ⟨278, false, (590649/1000000)⟩, ⟨57, true, (21799/200000)⟩, ⟨578, true, (131547/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [4, 28, 67, 72, 70, 23], ⟨369, true, (176641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [48, 36, 0, 73, 49, 26], ⟨146, false, (57521/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 2, 25, 19, 33, 22, 84], ⟨17, true, (15863/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [44, 63, 69, 70, 88, 9, 86], ⟨56, true, (421729/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [45, 64, 70, 71, 15, 23], ⟨67, true, (176103/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, true⟩, [46, 65, 71, 72, 13, 57], ⟨236, false, (167181/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [47, 66, 72, 73, 16, 24], ⟨267, true, (39713/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [48, 67, 73, 74, 24, 34], ⟨467, true, (26053/200000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (26053/200000)⟩, ⟨267, true, (39713/250000)⟩, ⟨236, false, (167181/500000)⟩, ⟨67, true, (176103/1000000)⟩, ⟨56, true, (421729/1000000)⟩, ⟨17, true, (15863/100000)⟩, ⟨146, false, (57521/100000)⟩, ⟨369, true, (176641/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [49, 68, 74, 75, 78, 8, 24], ⟨469, true, (171757/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [50, 69, 75, 76, 55, 11], ⟨568, false, (136909/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 32, 2, 73, 74, 72, 43], ⟨579, true, (16057/125000)⟩⟩, ⟨.polynomial 40, [95, 8, 74], ⟨14, true, (34463/100000)⟩⟩, ⟨.polynomial 41, [7, 93, 72], ⟨78, true, (362103/1000000)⟩⟩, ⟨.polynomial 43, [6, 87, 73], ⟨278, true, (86213/250000)⟩⟩, ⟨.polynomial 44, [86, 81, 6], ⟨347, true, (63253/200000)⟩⟩, ⟨.polynomial 45, [62, 0, 15], ⟨379, false, (389853/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, false, (389853/1000000)⟩, ⟨347, true, (63253/200000)⟩, ⟨278, true, (86213/250000)⟩, ⟨78, true, (362103/1000000)⟩, ⟨14, true, (34463/100000)⟩, ⟨579, true, (16057/125000)⟩, ⟨568, false, (136909/500000)⟩, ⟨469, true, (171757/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [82, 15, 74], ⟨389, true, (362641/1000000)⟩⟩, ⟨.polynomial 47, [44, 17, 74], ⟨489, true, (173393/500000)⟩⟩, ⟨.polynomial 48, [79, 7, 77], ⟨569, true, (39307/125000)⟩⟩, ⟨.polynomial 49, [26, 8, 76], ⟨589, true, (353003/1000000)⟩⟩, ⟨.polynomial 50, [105, 7, 35, 26, 75], ⟨37, true, (134833/500000)⟩⟩, ⟨.polynomial 51, [34, 86, 101, 45, 29], ⟨138, true, (24013/125000)⟩⟩, ⟨.polynomial 5, [7, 47, 92, 85, 70], ⟨479, true, (109591/1000000)⟩⟩, ⟨.polynomial 52, [8, 5, 94, 0, 70], ⟨478, true, (73521/500000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (73521/500000)⟩, ⟨479, true, (109591/1000000)⟩, ⟨138, true, (24013/125000)⟩, ⟨37, true, (134833/500000)⟩, ⟨589, true, (353003/1000000)⟩, ⟨569, true, (39307/125000)⟩, ⟨489, true, (173393/500000)⟩, ⟨389, true, (362641/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨478, true, (73521/500000)⟩, ⟨479, true, (109591/1000000)⟩, ⟨138, true, (24013/125000)⟩, ⟨37, true, (134833/500000)⟩, ⟨589, true, (353003/1000000)⟩, ⟨569, true, (39307/125000)⟩, ⟨389, true, (362641/1000000)⟩, ⟨379, false, (389853/1000000)⟩, ⟨347, true, (63253/200000)⟩, ⟨278, true, (86213/250000)⟩, ⟨78, true, (362103/1000000)⟩, ⟨14, true, (34463/100000)⟩, ⟨568, false, (136909/500000)⟩, ⟨469, true, (171757/500000)⟩, ⟨236, false, (167181/500000)⟩, ⟨56, true, (421729/1000000)⟩, ⟨568, true, (25997/200000)⟩, ⟨357, false, (335657/1000000)⟩, ⟨278, false, (590649/1000000)⟩, ⟨57, true, (21799/200000)⟩, ⟨179, true, (19089/200000)⟩, ⟨237, true, (219587/1000000)⟩, ⟨256, false, (145429/250000)⟩, ⟨123, true, (156149/500000)⟩, ⟨178, true, (133301/1000000)⟩, ⟨378, false, (2607/8000)⟩, ⟨145, false, (153/500)⟩, ⟨235, true, (406823/1000000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 25, 27, 29, 30, 33, 34, 36, 37, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [61, 4, 59, 46, 28], ⟨259, true, (265867/1000000)⟩⟩, ⟨.polynomial 9, [61, 17, 60, 46, 23], ⟨578, true, (131731/1000000)⟩⟩, ⟨.polynomial 54, [71, 59, 13, 25, 37], ⟨13, true, (196429/1000000)⟩⟩, ⟨.polynomial 55, [0, 49, 68, 56, 43], ⟨139, true, (115019/1000000)⟩⟩, ⟨.polynomial 56, [7, 48, 14, 55, 29], ⟨67, true, (180297/1000000)⟩⟩, ⟨.polynomial 57, [26, 49, 14, 56, 30], ⟨267, true, (80541/500000)⟩⟩, ⟨.polynomial 58, [14, 50, 57, 6, 31], ⟨467, true, (132221/1000000)⟩⟩, ⟨.polynomial 10, [15, 48, 56, 8, 14], ⟨478, true, (76937/500000)⟩⟩]
def state18 : List Endpoint := [⟨478, true, (76937/500000)⟩, ⟨467, true, (132221/1000000)⟩, ⟨267, true, (80541/500000)⟩, ⟨67, true, (180297/1000000)⟩, ⟨139, true, (115019/1000000)⟩, ⟨13, true, (196429/1000000)⟩, ⟨578, true, (131731/1000000)⟩, ⟨259, true, (265867/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [67, 52, 66, 6, 26], ⟨568, true, (65007/500000)⟩⟩, ⟨.polynomial 14, [63, 55, 5, 57, 38], ⟨149, true, (1249/12500)⟩⟩, ⟨.polynomial 61, [6, 51, 16, 30, 17], ⟨189, true, (5811/50000)⟩⟩, ⟨.polynomial 17, [35, 38, 60, 72, 13, 71, 45], ⟨137, true, (47199/200000)⟩⟩, ⟨.polynomial 59, [61, 11, 53, 39, 18, 72, 46], ⟨379, true, (7151/40000)⟩⟩, ⟨.polynomial 62, [54, 70, 2, 21, 33, 68, 44], ⟨178, true, (135151/1000000)⟩⟩, ⟨.polynomial 60, [71, 57, 4, 65, 10, 7, 45], ⟨167, true, (27307/250000)⟩⟩, ⟨.polynomial 63, [83, 59, 67, 79, 34, 65, 27], ⟨37, true, (279123/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (279123/1000000)⟩, ⟨167, true, (27307/250000)⟩, ⟨178, true, (135151/1000000)⟩, ⟨379, true, (7151/40000)⟩, ⟨137, true, (47199/200000)⟩, ⟨189, true, (5811/50000)⟩, ⟨149, true, (1249/12500)⟩, ⟨568, true, (65007/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [11, 80, 60], ⟨78, true, (366297/1000000)⟩⟩, ⟨.polynomial 29, [11, 75, 61], ⟨278, true, (173541/500000)⟩⟩, ⟨.polynomial 31, [74, 69, 11], ⟨347, true, (318221/1000000)⟩⟩, ⟨.polynomial 33, [11, 20, 60], ⟨489, true, (71293/200000)⟩⟩, ⟨.polynomial 64, [1, 53], ⟨357, true, (46967/500000)⟩⟩, ⟨.polynomial 36, [70, 38], ⟨358, true, (187457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [61, 13, 86, 37, 92, 56], ⟨256, false, (290183/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 21, 6, 42, 94, 50, 86], ⟨237, true, (4483/20000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (4483/20000)⟩, ⟨256, false, (290183/500000)⟩, ⟨358, true, (187457/1000000)⟩, ⟨357, true, (46967/500000)⟩, ⟨489, true, (71293/200000)⟩, ⟨347, true, (318221/1000000)⟩, ⟨278, true, (173541/500000)⟩, ⟨78, true, (366297/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 22, 7, 43, 89, 70, 13], ⟨179, true, (95887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [62, 4, 85, 1, 61, 55], ⟨378, false, (325801/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [3, 71, 20, 86, 63, 40], ⟨237, false, (113049/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [4, 72, 21, 87, 86, 18], ⟨578, true, (132043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [62, 0, 10, 88, 98, 94], ⟨57, true, (109107/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [63, 1, 11, 89, 63], ⟨278, false, (590153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [64, 2, 12, 90, 68, 63, 85], ⟨347, false, (56869/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [65, 3, 13, 91, 68, 9], ⟨357, false, (20319/62500)⟩⟩]
def state21 : List Endpoint := [⟨357, false, (20319/62500)⟩, ⟨347, false, (56869/125000)⟩, ⟨278, false, (590153/1000000)⟩, ⟨57, true, (109107/1000000)⟩, ⟨578, true, (132043/1000000)⟩, ⟨237, false, (113049/200000)⟩, ⟨378, false, (325801/1000000)⟩, ⟨179, true, (95887/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [66, 4, 14, 92, 66], ⟨578, false, (187557/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [3, 77, 91, 27, 92, 5], ⟨568, true, (130173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [66, 81, 22, 15, 88, 24], ⟨479, true, (109913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [4, 28, 86, 91, 89, 22], ⟨369, true, (17841/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [67, 49, 0, 92, 68, 26], ⟨146, false, (573277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 2, 24, 18, 34, 48, 102], ⟨17, true, (10133/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [12, 82, 88, 89, 106, 9, 104], ⟨56, true, (52731/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [13, 83, 89, 90, 23, 22], ⟨67, true, (36847/200000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (36847/200000)⟩, ⟨56, true, (52731/125000)⟩, ⟨17, true, (10133/62500)⟩, ⟨146, false, (573277/1000000)⟩, ⟨369, true, (17841/100000)⟩, ⟨479, true, (109913/1000000)⟩, ⟨568, true, (130173/1000000)⟩, ⟨578, false, (187557/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨67, true, (36847/200000)⟩, ⟨56, true, (52731/125000)⟩, ⟨17, true, (10133/62500)⟩, ⟨146, false, (573277/1000000)⟩, ⟨369, true, (17841/100000)⟩, ⟨479, true, (109913/1000000)⟩, ⟨568, true, (130173/1000000)⟩, ⟨578, false, (187557/500000)⟩, ⟨357, false, (20319/62500)⟩, ⟨278, false, (590153/1000000)⟩, ⟨57, true, (109107/1000000)⟩, ⟨578, true, (132043/1000000)⟩, ⟨237, false, (113049/200000)⟩, ⟨378, false, (325801/1000000)⟩, ⟨179, true, (95887/1000000)⟩, ⟨237, true, (4483/20000)⟩, ⟨256, false, (290183/500000)⟩, ⟨357, true, (46967/500000)⟩, ⟨489, true, (71293/200000)⟩, ⟨347, true, (318221/1000000)⟩, ⟨278, true, (173541/500000)⟩, ⟨37, true, (279123/1000000)⟩, ⟨167, true, (27307/250000)⟩, ⟨178, true, (135151/1000000)⟩, ⟨137, true, (47199/200000)⟩, ⟨149, true, (1249/12500)⟩, ⟨478, true, (76937/500000)⟩, ⟨569, true, (39307/125000)⟩, ⟨123, true, (156149/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 30, 32, 45, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [13, 46, 52, 53, 15, 20], ⟨267, true, (81529/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [14, 47, 53, 54, 20, 27], ⟨467, true, (134759/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [15, 48, 54, 55, 57, 7, 20], ⟨469, true, (347019/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 49, 55, 56, 35, 10], ⟨568, false, (270211/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 26, 2, 53, 54, 52, 31], ⟨579, true, (5157/40000)⟩⟩, ⟨.polynomial 40, [73, 7, 54], ⟨14, true, (10879/31250)⟩⟩, ⟨.polynomial 41, [6, 71, 52], ⟨78, true, (74047/200000)⟩⟩, ⟨.polynomial 0, [22, 68, 24], ⟨235, true, (102771/250000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (102771/250000)⟩, ⟨78, true, (74047/200000)⟩, ⟨14, true, (10879/31250)⟩, ⟨579, true, (5157/40000)⟩, ⟨568, false, (270211/1000000)⟩, ⟨469, true, (347019/1000000)⟩, ⟨467, true, (134759/1000000)⟩, ⟨267, true, (81529/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [7, 67, 54], ⟨278, true, (174529/500000)⟩⟩, ⟨.polynomial 44, [66, 62, 7], ⟨347, true, (320759/1000000)⟩⟩, ⟨.polynomial 45, [43, 0, 15], ⟨379, false, (96131/250000)⟩⟩, ⟨.polynomial 46, [63, 15, 55], ⟨389, true, (36441/100000)⟩⟩, ⟨.polynomial 48, [59, 7, 57], ⟨569, true, (12597/40000)⟩⟩, ⟨.polynomial 49, [24, 8, 56], ⟨589, true, (22123/62500)⟩⟩, ⟨.polynomial 51, [42, 65, 78, 38, 26], ⟨138, true, (7719/40000)⟩⟩, ⟨.polynomial 5, [5, 40, 70, 64, 49], ⟨479, true, (55101/500000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (55101/500000)⟩, ⟨138, true, (7719/40000)⟩, ⟨589, true, (22123/62500)⟩, ⟨569, true, (12597/40000)⟩, ⟨389, true, (36441/100000)⟩, ⟨379, false, (96131/250000)⟩, ⟨347, true, (320759/1000000)⟩, ⟨278, true, (174529/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 53, [78, 2, 76, 64, 46], ⟨259, true, (266377/1000000)⟩⟩, ⟨.polynomial 9, [78, 23, 77, 64, 33], ⟨578, true, (33017/250000)⟩⟩, ⟨.polynomial 54, [88, 76, 12, 46, 55], ⟨13, true, (7907/40000)⟩⟩, ⟨.polynomial 55, [0, 67, 85, 73, 61], ⟨139, true, (57597/500000)⟩⟩, ⟨.polynomial 56, [41, 66, 13, 73, 33], ⟨67, true, (185359/1000000)⟩⟩, ⟨.polynomial 57, [36, 67, 12, 74, 34], ⟨267, true, (81811/500000)⟩⟩, ⟨.polynomial 58, [12, 68, 75, 48, 35], ⟨467, true, (33871/250000)⟩⟩, ⟨.polynomial 10, [13, 66, 74, 7, 12], ⟨478, true, (157537/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (157537/1000000)⟩, ⟨467, true, (33871/250000)⟩, ⟨267, true, (81811/500000)⟩, ⟨67, true, (185359/1000000)⟩, ⟨139, true, (57597/500000)⟩, ⟨13, true, (7907/40000)⟩, ⟨578, true, (33017/250000)⟩, ⟨259, true, (266377/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 12, [84, 70, 83, 6, 33], ⟨568, true, (2034/15625)⟩⟩, ⟨.polynomial 14, [80, 73, 5, 75, 56], ⟨149, true, (99941/1000000)⟩⟩, ⟨.polynomial 61, [6, 69, 14, 40, 15], ⟨189, true, (118731/1000000)⟩⟩, ⟨.polynomial 17, [50, 19, 78, 89, 12, 88, 63], ⟨137, true, (59431/250000)⟩⟩, ⟨.polynomial 59, [79, 11, 71, 20, 16, 89, 64], ⟨379, true, (179637/1000000)⟩⟩, ⟨.polynomial 62, [72, 87, 2, 19, 43, 85, 62], ⟨178, true, (13683/100000)⟩⟩, ⟨.polynomial 60, [88, 75, 4, 83, 10, 7, 63], ⟨167, true, (2743/25000)⟩⟩, ⟨.polynomial 63, [100, 77, 48, 96, 41, 83, 27], ⟨37, true, (283209/1000000)⟩⟩]
def state26 : List Endpoint := [⟨37, true, (283209/1000000)⟩, ⟨167, true, (2743/25000)⟩, ⟨178, true, (13683/100000)⟩, ⟨379, true, (179637/1000000)⟩, ⟨137, true, (59431/250000)⟩, ⟨189, true, (118731/1000000)⟩, ⟨149, true, (99941/1000000)⟩, ⟨568, true, (2034/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨37, true, (283209/1000000)⟩, ⟨167, true, (2743/25000)⟩, ⟨178, true, (13683/100000)⟩, ⟨379, true, (179637/1000000)⟩, ⟨137, true, (59431/250000)⟩, ⟨189, true, (118731/1000000)⟩, ⟨149, true, (99941/1000000)⟩, ⟨568, true, (2034/15625)⟩, ⟨478, true, (157537/1000000)⟩, ⟨467, true, (33871/250000)⟩, ⟨267, true, (81811/500000)⟩, ⟨67, true, (185359/1000000)⟩, ⟨13, true, (7907/40000)⟩, ⟨578, true, (33017/250000)⟩, ⟨479, true, (55101/500000)⟩, ⟨569, true, (12597/40000)⟩, ⟨235, true, (102771/250000)⟩, ⟨14, true, (10879/31250)⟩, ⟨469, true, (347019/1000000)⟩, ⟨56, true, (52731/125000)⟩, ⟨357, false, (20319/62500)⟩, ⟨57, true, (109107/1000000)⟩, ⟨123, true, (156149/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 19, 24, 26, 29, 33, 40, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [11, 59, 40], ⟨78, true, (371359/1000000)⟩⟩, ⟨.polynomial 29, [11, 54, 41], ⟨278, true, (174811/500000)⟩⟩, ⟨.polynomial 31, [53, 49, 11], ⟨347, true, (80371/250000)⟩⟩, ⟨.polynomial 33, [11, 17, 40], ⟨489, true, (360739/1000000)⟩⟩, ⟨.polynomial 64, [1, 33], ⟨357, true, (94897/1000000)⟩⟩, ⟨.polynomial 36, [50, 25], ⟨358, true, (38067/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [41, 13, 65, 25, 72, 22, 64], ⟨236, true, (507/4000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [42, 14, 66, 26, 72, 37], ⟨256, false, (580181/1000000)⟩⟩]
def state27 : List Endpoint := [⟨256, false, (580181/1000000)⟩, ⟨236, true, (507/4000)⟩, ⟨358, true, (38067/200000)⟩, ⟨357, true, (94897/1000000)⟩, ⟨489, true, (360739/1000000)⟩, ⟨347, true, (80371/250000)⟩, ⟨278, true, (174811/500000)⟩, ⟨78, true, (371359/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [43, 21, 7, 29, 74, 24, 66], ⟨237, true, (28471/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [44, 22, 8, 30, 69, 51, 14], ⟨179, true, (96203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [43, 5, 65, 1, 43], ⟨237, false, (141273/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [44, 6, 66, 2, 43, 37], ⟨378, false, (13029/40000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [4, 53, 22, 67, 66, 19], ⟨578, true, (132111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [43, 0, 11, 68, 78, 74], ⟨57, true, (109123/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [44, 1, 12, 69, 44], ⟨278, false, (118017/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [45, 2, 13, 70, 49, 44, 65], ⟨347, false, (1419/3125)⟩⟩]
def state28 : List Endpoint := [⟨347, false, (1419/3125)⟩, ⟨278, false, (118017/200000)⟩, ⟨57, true, (109123/1000000)⟩, ⟨578, true, (132111/1000000)⟩, ⟨378, false, (13029/40000)⟩, ⟨237, false, (141273/250000)⟩, ⟨179, true, (96203/1000000)⟩, ⟨237, true, (28471/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [46, 3, 14, 71, 49, 10], ⟨357, false, (322429/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [47, 4, 15, 72, 47], ⟨578, false, (186287/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [3, 58, 71, 28, 72, 5], ⟨568, true, (65099/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [47, 62, 23, 16, 68, 25], ⟨479, true, (110293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [4, 29, 67, 71, 69, 23], ⟨369, true, (178929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [48, 39, 0, 72, 49, 27], ⟨146, false, (143179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 2, 25, 19, 34, 39, 82], ⟨17, true, (81691/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [11, 63, 69, 70, 86, 9, 84], ⟨56, true, (52741/125000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (52741/125000)⟩, ⟨17, true, (81691/500000)⟩, ⟨146, false, (143179/250000)⟩, ⟨369, true, (178929/1000000)⟩, ⟨479, true, (110293/1000000)⟩, ⟨568, true, (65099/500000)⟩, ⟨578, false, (186287/500000)⟩, ⟨357, false, (322429/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [12, 64, 70, 71, 24, 23], ⟨67, true, (18689/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [13, 65, 71, 72, 16, 23], ⟨267, true, (82427/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [14, 66, 72, 73, 23, 34], ⟨467, true, (2137/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [15, 67, 73, 74, 76, 7, 23], ⟨469, true, (348457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 68, 74, 75, 54, 10], ⟨568, false, (13473/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 30, 2, 72, 73, 71, 44], ⟨579, true, (129037/1000000)⟩⟩, ⟨.polynomial 40, [92, 7, 73], ⟨14, true, (174691/500000)⟩⟩, ⟨.polynomial 41, [6, 90, 71], ⟨78, true, (37289/100000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (37289/100000)⟩, ⟨14, true, (174691/500000)⟩, ⟨579, true, (129037/1000000)⟩, ⟨568, false, (13473/50000)⟩, ⟨469, true, (348457/1000000)⟩, ⟨467, true, (2137/15625)⟩, ⟨267, true, (82427/500000)⟩, ⟨67, true, (18689/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [25, 89, 83], ⟨234, true, (1251/4000)⟩⟩, ⟨.polynomial 0, [24, 88, 28], ⟨235, true, (83133/200000)⟩⟩, ⟨.polynomial 43, [8, 87, 74], ⟨278, true, (175427/500000)⟩⟩, ⟨.polynomial 44, [86, 82, 8], ⟨347, true, (20173/62500)⟩⟩, ⟨.polynomial 45, [63, 0, 16], ⟨379, false, (76427/200000)⟩⟩, ⟨.polynomial 46, [83, 16, 75], ⟨389, true, (364929/1000000)⟩⟩, ⟨.polynomial 48, [79, 8, 77], ⟨569, true, (315037/1000000)⟩⟩, ⟨.polynomial 49, [26, 9, 76], ⟨589, true, (88537/250000)⟩⟩]
def state31 : List Endpoint := [⟨589, true, (88537/250000)⟩, ⟨569, true, (315037/1000000)⟩, ⟨389, true, (364929/1000000)⟩, ⟨379, false, (76427/200000)⟩, ⟨347, true, (20173/62500)⟩, ⟨278, true, (175427/500000)⟩, ⟨235, true, (83133/200000)⟩, ⟨234, true, (1251/4000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨589, true, (88537/250000)⟩, ⟨569, true, (315037/1000000)⟩, ⟨389, true, (364929/1000000)⟩, ⟨379, false, (76427/200000)⟩, ⟨347, true, (20173/62500)⟩, ⟨278, true, (175427/500000)⟩, ⟨235, true, (83133/200000)⟩, ⟨234, true, (1251/4000)⟩, ⟨78, true, (37289/100000)⟩, ⟨14, true, (174691/500000)⟩, ⟨568, false, (13473/50000)⟩, ⟨469, true, (348457/1000000)⟩, ⟨56, true, (52741/125000)⟩, ⟨568, true, (65099/500000)⟩, ⟨357, false, (322429/1000000)⟩, ⟨278, false, (118017/200000)⟩, ⟨57, true, (109123/1000000)⟩, ⟨378, false, (13029/40000)⟩, ⟨237, false, (141273/250000)⟩, ⟨179, true, (96203/1000000)⟩, ⟨237, true, (28471/125000)⟩, ⟨256, false, (580181/1000000)⟩, ⟨357, true, (94897/1000000)⟩, ⟨37, true, (283209/1000000)⟩, ⟨178, true, (13683/100000)⟩, ⟨137, true, (59431/250000)⟩, ⟨149, true, (99941/1000000)⟩, ⟨478, true, (157537/1000000)⟩, ⟨123, true, (156149/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 21, 23, 25, 26, 28, 29, 30, 31, 32, 35, 40, 42, 44, 46, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 51, [28, 51, 64, 25, 18], ⟨138, true, (6041/31250)⟩⟩, ⟨.polynomial 5, [5, 27, 56, 50, 35], ⟨479, true, (110439/1000000)⟩⟩, ⟨.polynomial 53, [64, 2, 62, 50, 32], ⟨259, true, (33309/125000)⟩⟩, ⟨.polynomial 9, [64, 16, 63, 50, 24], ⟨578, true, (66057/500000)⟩⟩, ⟨.polynomial 54, [74, 62, 13, 32, 41], ⟨13, true, (99061/500000)⟩⟩, ⟨.polynomial 55, [0, 53, 71, 59, 47], ⟨139, true, (115257/1000000)⟩⟩, ⟨.polynomial 56, [29, 52, 14, 59, 23], ⟨67, true, (187327/1000000)⟩⟩, ⟨.polynomial 57, [27, 53, 12, 60, 24], ⟨267, true, (82603/500000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (82603/500000)⟩, ⟨67, true, (187327/1000000)⟩, ⟨139, true, (115257/1000000)⟩, ⟨13, true, (99061/500000)⟩, ⟨578, true, (66057/500000)⟩, ⟨259, true, (33309/125000)⟩, ⟨479, true, (110439/1000000)⟩, ⟨138, true, (6041/31250)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 58, [12, 54, 61, 35, 25], ⟨467, true, (27427/200000)⟩⟩, ⟨.polynomial 10, [13, 52, 60, 7, 12], ⟨478, true, (9949/62500)⟩⟩, ⟨.polynomial 12, [70, 56, 69, 6, 25], ⟨568, true, (130199/1000000)⟩⟩, ⟨.polynomial 14, [66, 59, 5, 61, 42], ⟨149, true, (99949/1000000)⟩⟩, ⟨.polynomial 61, [6, 55, 14, 31, 15], ⟨189, true, (119921/1000000)⟩⟩, ⟨.polynomial 17, [37, 19, 64, 75, 12, 74, 49], ⟨137, true, (119689/500000)⟩⟩, ⟨.polynomial 59, [65, 11, 57, 20, 16, 75, 50], ⟨379, true, (45063/250000)⟩⟩, ⟨.polynomial 62, [58, 73, 2, 19, 34, 71, 48], ⟨178, true, (13763/100000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (13763/100000)⟩, ⟨379, true, (45063/250000)⟩, ⟨137, true, (119689/500000)⟩, ⟨189, true, (119921/1000000)⟩, ⟨149, true, (99949/1000000)⟩, ⟨568, true, (130199/1000000)⟩, ⟨478, true, (9949/62500)⟩, ⟨467, true, (27427/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [74, 61, 4, 69, 10, 7, 49], ⟨167, true, (21993/200000)⟩⟩, ⟨.polynomial 63, [86, 63, 39, 82, 33, 69, 27], ⟨37, true, (17771/62500)⟩⟩, ⟨.polynomial 26, [11, 83, 64], ⟨78, true, (373327/1000000)⟩⟩, ⟨.polynomial 29, [11, 78, 65], ⟨278, true, (175603/500000)⟩⟩, ⟨.polynomial 31, [77, 73, 11], ⟨347, true, (64627/200000)⟩⟩, ⟨.polynomial 33, [11, 19, 64], ⟨489, true, (362623/1000000)⟩⟩, ⟨.polynomial 64, [1, 57], ⟨357, true, (11923/125000)⟩⟩, ⟨.polynomial 36, [74, 37], ⟨358, true, (23883/125000)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (23883/125000)⟩, ⟨357, true, (11923/125000)⟩, ⟨489, true, (362623/1000000)⟩, ⟨347, true, (64627/200000)⟩, ⟨278, true, (175603/500000)⟩, ⟨78, true, (373327/1000000)⟩, ⟨37, true, (17771/62500)⟩, ⟨167, true, (21993/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [31], ⟨123, true, (1251/4000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 14, 90, 37, 97, 31, 89], ⟨236, true, (31809/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [67, 15, 91, 38, 97, 62], ⟨256, false, (116031/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 23, 8, 43, 99, 33, 91], ⟨237, true, (230433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 24, 9, 44, 94, 76, 15], ⟨179, true, (96351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [68, 6, 90, 1, 68], ⟨237, false, (112921/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [69, 7, 91, 2, 68, 62], ⟨378, false, (325687/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [4, 78, 23, 92, 91, 20], ⟨578, true, (3303/25000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (3303/25000)⟩, ⟨378, false, (325687/1000000)⟩, ⟨237, false, (112921/200000)⟩, ⟨179, true, (96351/1000000)⟩, ⟨237, true, (230433/1000000)⟩, ⟨256, false, (116031/200000)⟩, ⟨236, true, (31809/250000)⟩, ⟨123, true, (1251/4000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨578, true, (3303/25000)⟩, ⟨378, false, (325687/1000000)⟩, ⟨237, false, (112921/200000)⟩, ⟨179, true, (96351/1000000)⟩, ⟨237, true, (230433/1000000)⟩, ⟨256, false, (116031/200000)⟩, ⟨236, true, (31809/250000)⟩, ⟨123, true, (1251/4000)⟩, ⟨358, true, (23883/125000)⟩, ⟨357, true, (11923/125000)⟩, ⟨489, true, (362623/1000000)⟩, ⟨347, true, (64627/200000)⟩, ⟨278, true, (175603/500000)⟩, ⟨78, true, (373327/1000000)⟩, ⟨37, true, (17771/62500)⟩, ⟨167, true, (21993/200000)⟩, ⟨178, true, (13763/100000)⟩, ⟨379, true, (45063/250000)⟩, ⟨137, true, (119689/500000)⟩, ⟨149, true, (99949/1000000)⟩, ⟨478, true, (9949/62500)⟩, ⟨467, true, (27427/200000)⟩, ⟨267, true, (82603/500000)⟩, ⟨13, true, (99061/500000)⟩, ⟨569, true, (315037/1000000)⟩, ⟨14, true, (174691/500000)⟩, ⟨469, true, (348457/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11642842763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 27, 33, 41, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [34, 0, 12, 59, 69, 65], ⟨57, true, (873/8000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [35, 1, 13, 60, 35], ⟨278, false, (147519/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [36, 2, 14, 61, 40, 35, 56], ⟨347, false, (453537/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [37, 3, 15, 62, 40, 11], ⟨357, false, (320883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [38, 4, 16, 63, 38], ⟨578, false, (37099/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [3, 49, 62, 27, 63, 5], ⟨568, true, (65101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [38, 53, 24, 17, 59, 25], ⟨479, true, (27621/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [4, 28, 58, 62, 60, 24], ⟨369, true, (179269/1000000)⟩⟩]
def state36 : List Endpoint := [⟨369, true, (179269/1000000)⟩, ⟨479, true, (27621/250000)⟩, ⟨568, true, (65101/500000)⟩, ⟨578, false, (37099/100000)⟩, ⟨357, false, (320883/1000000)⟩, ⟨347, false, (453537/1000000)⟩, ⟨278, false, (147519/250000)⟩, ⟨57, true, (873/8000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [39, 34, 0, 63, 40, 27], ⟨146, false, (11447/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 2, 26, 20, 32, 34, 73], ⟨17, true, (163937/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [11, 54, 60, 61, 77, 9, 75], ⟨56, true, (210983/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [12, 55, 61, 62, 25, 24], ⟨67, true, (37559/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [13, 56, 62, 63, 16, 24], ⟨267, true, (166087/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [14, 57, 63, 64, 24, 33], ⟨467, true, (68863/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [15, 58, 64, 65, 67, 7, 24], ⟨469, true, (69821/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 59, 65, 66, 45, 10], ⟨568, false, (53799/200000)⟩⟩]
def state37 : List Endpoint := [⟨568, false, (53799/200000)⟩, ⟨469, true, (69821/200000)⟩, ⟨467, true, (68863/500000)⟩, ⟨267, true, (166087/1000000)⟩, ⟨67, true, (37559/200000)⟩, ⟨56, true, (210983/500000)⟩, ⟨17, true, (163937/1000000)⟩, ⟨146, false, (11447/20000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 31, 2, 63, 64, 62, 40], ⟨579, true, (64539/500000)⟩⟩, ⟨.polynomial 40, [83, 7, 64], ⟨14, true, (349937/1000000)⟩⟩, ⟨.polynomial 41, [6, 81, 62], ⟨78, true, (74759/200000)⟩⟩, ⟨.polynomial 42, [25, 80, 74], ⟨234, true, (78309/250000)⟩⟩, ⟨.polynomial 0, [24, 79, 29], ⟨235, true, (418817/1000000)⟩⟩, ⟨.polynomial 43, [8, 78, 65], ⟨278, true, (352087/1000000)⟩⟩, ⟨.polynomial 44, [77, 73, 8], ⟨347, true, (161863/500000)⟩⟩, ⟨.polynomial 45, [54, 0, 16], ⟨379, false, (190493/500000)⟩⟩]
def state38 : List Endpoint := [⟨379, false, (190493/500000)⟩, ⟨347, true, (161863/500000)⟩, ⟨278, true, (352087/1000000)⟩, ⟨235, true, (418817/1000000)⟩, ⟨234, true, (78309/250000)⟩, ⟨78, true, (74759/200000)⟩, ⟨14, true, (349937/1000000)⟩, ⟨579, true, (64539/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [74, 16, 66], ⟨389, true, (365269/1000000)⟩⟩, ⟨.polynomial 48, [70, 8, 68], ⟨569, true, (157539/500000)⟩⟩, ⟨.polynomial 49, [26, 9, 67], ⟨589, true, (177099/500000)⟩⟩, ⟨.polynomial 51, [34, 76, 89, 45, 29], ⟨138, true, (7759/40000)⟩⟩, ⟨.polynomial 5, [5, 47, 81, 75, 60], ⟨479, true, (110551/1000000)⟩⟩, ⟨.polynomial 53, [89, 2, 87, 75, 57], ⟨259, true, (266499/1000000)⟩⟩, ⟨.polynomial 9, [89, 24, 88, 75, 35], ⟨578, true, (132121/1000000)⟩⟩, ⟨.polynomial 54, [99, 87, 13, 38, 66], ⟨13, true, (397/2000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (397/2000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨259, true, (266499/1000000)⟩, ⟨479, true, (110551/1000000)⟩, ⟨138, true, (7759/40000)⟩, ⟨589, true, (177099/500000)⟩, ⟨569, true, (157539/500000)⟩, ⟨389, true, (365269/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (397/2000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨259, true, (266499/1000000)⟩, ⟨479, true, (110551/1000000)⟩, ⟨138, true, (7759/40000)⟩, ⟨569, true, (157539/500000)⟩, ⟨389, true, (365269/1000000)⟩, ⟨379, false, (190493/500000)⟩, ⟨347, true, (161863/500000)⟩, ⟨278, true, (352087/1000000)⟩, ⟨235, true, (418817/1000000)⟩, ⟨234, true, (78309/250000)⟩, ⟨78, true, (74759/200000)⟩, ⟨14, true, (349937/1000000)⟩, ⟨568, false, (53799/200000)⟩, ⟨469, true, (69821/200000)⟩, ⟨56, true, (210983/500000)⟩, ⟨568, true, (65101/500000)⟩, ⟨357, false, (320883/1000000)⟩, ⟨57, true, (873/8000)⟩, ⟨378, false, (325687/1000000)⟩, ⟨179, true, (96351/1000000)⟩, ⟨237, true, (230433/1000000)⟩, ⟨357, true, (11923/125000)⟩, ⟨37, true, (17771/62500)⟩, ⟨178, true, (13763/100000)⟩, ⟨478, true, (9949/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 26, 28, 31, 33, 35, 36, 41, 46, 48, 52, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [0, 46, 64, 52, 40], ⟨139, true, (11531/100000)⟩⟩, ⟨.polynomial 56, [25, 45, 13, 52, 21], ⟨67, true, (187929/1000000)⟩⟩, ⟨.polynomial 57, [24, 46, 11, 53, 22], ⟨267, true, (83169/500000)⟩⟩, ⟨.polynomial 58, [11, 47, 54, 29, 23], ⟨467, true, (27579/200000)⟩⟩, ⟨.polynomial 10, [12, 45, 53, 7, 11], ⟨478, true, (7999/50000)⟩⟩, ⟨.polynomial 14, [58, 51, 4, 53, 34], ⟨149, true, (24989/250000)⟩⟩, ⟨.polynomial 61, [5, 47, 12, 27, 13], ⟨189, true, (120523/1000000)⟩⟩, ⟨.polynomial 17, [32, 17, 56, 67, 11, 66, 41], ⟨137, true, (240393/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (240393/1000000)⟩, ⟨189, true, (120523/1000000)⟩, ⟨149, true, (24989/250000)⟩, ⟨478, true, (7999/50000)⟩, ⟨467, true, (27579/200000)⟩, ⟨267, true, (83169/500000)⟩, ⟨67, true, (187929/1000000)⟩, ⟨139, true, (11531/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [57, 10, 49, 18, 14, 67, 42], ⟨379, true, (180659/1000000)⟩⟩, ⟨.polynomial 62, [50, 65, 2, 17, 30, 63, 40], ⟨178, true, (138027/1000000)⟩⟩, ⟨.polynomial 60, [66, 53, 4, 61, 9, 6, 41], ⟨167, true, (55041/500000)⟩⟩, ⟨.polynomial 63, [78, 55, 34, 74, 30, 61, 25], ⟨37, true, (284997/1000000)⟩⟩, ⟨.polynomial 26, [10, 75, 56], ⟨78, true, (373929/1000000)⟩⟩, ⟨.polynomial 29, [10, 70, 57], ⟨278, true, (176169/500000)⟩⟩, ⟨.polynomial 31, [69, 65, 10], ⟨347, true, (64779/200000)⟩⟩, ⟨.polynomial 33, [10, 18, 56], ⟨489, true, (363531/1000000)⟩⟩]
def state41 : List Endpoint := [⟨489, true, (363531/1000000)⟩, ⟨347, true, (64779/200000)⟩, ⟨278, true, (176169/500000)⟩, ⟨78, true, (373929/1000000)⟩, ⟨37, true, (284997/1000000)⟩, ⟨167, true, (55041/500000)⟩, ⟨178, true, (138027/1000000)⟩, ⟨379, true, (180659/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [1, 49], ⟨357, true, (95609/1000000)⟩⟩, ⟨.polynomial 36, [66, 35], ⟨358, true, (95743/500000)⟩⟩, ⟨.polynomial 37, [29], ⟨123, true, (78309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 36, 82, 35, 88, 29, 81], ⟨236, true, (12757/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [59, 21, 7, 39, 89, 30, 82], ⟨237, true, (231999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 22, 8, 40, 85, 67, 14], ⟨179, true, (48213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [59, 5, 81, 1, 59], ⟨237, false, (28219/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [60, 6, 82, 2, 59, 53], ⟨378, false, (325669/1000000)⟩⟩]
def state42 : List Endpoint := [⟨378, false, (325669/1000000)⟩, ⟨237, false, (28219/50000)⟩, ⟨179, true, (48213/500000)⟩, ⟨237, true, (231999/1000000)⟩, ⟨236, true, (12757/100000)⟩, ⟨123, true, (78309/250000)⟩, ⟨358, true, (95743/500000)⟩, ⟨357, true, (95609/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [58, 25, 10, 83, 62, 57, 78], ⟨347, false, (113287/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [59, 26, 11, 84, 62, 7], ⟨357, false, (319789/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [60, 27, 12, 85, 60], ⟨578, false, (184929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [59, 74, 19, 12, 80, 21], ⟨479, true, (110573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [3, 24, 79, 83, 81, 19], ⟨369, true, (179507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [60, 44, 0, 84, 61, 23], ⟨146, false, (572093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 2, 21, 15, 30, 43, 94], ⟨17, true, (657/4000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [7, 75, 81, 82, 98, 50, 96], ⟨56, true, (421983/1000000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (421983/1000000)⟩, ⟨17, true, (657/4000)⟩, ⟨146, false, (572093/1000000)⟩, ⟨369, true, (179507/1000000)⟩, ⟨479, true, (110573/1000000)⟩, ⟨578, false, (184929/500000)⟩, ⟨357, false, (319789/1000000)⟩, ⟨347, false, (113287/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [8, 76, 82, 83, 20, 19], ⟨67, true, (94083/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [9, 77, 83, 84, 12, 19], ⟨267, true, (83433/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [10, 78, 84, 85, 19, 29], ⟨467, true, (69089/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [11, 79, 85, 86, 88, 7, 19], ⟨469, true, (43677/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 80, 86, 87, 66, 9], ⟨568, false, (53733/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 26, 2, 84, 85, 83, 42], ⟨579, true, (129101/1000000)⟩⟩, ⟨.polynomial 40, [104, 7, 85], ⟨14, true, (1401/4000)⟩⟩, ⟨.polynomial 41, [6, 102, 83], ⟨78, true, (187083/500000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (187083/500000)⟩, ⟨14, true, (1401/4000)⟩, ⟨579, true, (129101/1000000)⟩, ⟨568, false, (53733/200000)⟩, ⟨469, true, (43677/125000)⟩, ⟨467, true, (69089/500000)⟩, ⟨267, true, (83433/500000)⟩, ⟨67, true, (94083/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨78, true, (187083/500000)⟩, ⟨14, true, (1401/4000)⟩, ⟨579, true, (129101/1000000)⟩, ⟨568, false, (53733/200000)⟩, ⟨469, true, (43677/125000)⟩, ⟨467, true, (69089/500000)⟩, ⟨267, true, (83433/500000)⟩, ⟨56, true, (421983/1000000)⟩, ⟨369, true, (179507/1000000)⟩, ⟨479, true, (110573/1000000)⟩, ⟨357, false, (319789/1000000)⟩, ⟨378, false, (325669/1000000)⟩, ⟨237, false, (28219/50000)⟩, ⟨179, true, (48213/500000)⟩, ⟨237, true, (231999/1000000)⟩, ⟨236, true, (12757/100000)⟩, ⟨123, true, (78309/250000)⟩, ⟨357, true, (95609/1000000)⟩, ⟨37, true, (284997/1000000)⟩, ⟨178, true, (138027/1000000)⟩, ⟨137, true, (240393/1000000)⟩, ⟨149, true, (24989/250000)⟩, ⟨478, true, (7999/50000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨568, true, (65101/500000)⟩, ⟨57, true, (873/8000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 28, 30, 32, 34, 35, 41, 57, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 42, [15, 60, 54], ⟨234, true, (31357/100000)⟩⟩, ⟨.polynomial 0, [15, 59, 18], ⟨235, true, (6572/15625)⟩⟩, ⟨.polynomial 43, [8, 58, 45], ⟨278, true, (176433/500000)⟩⟩, ⟨.polynomial 44, [57, 53, 8], ⟨347, true, (162089/500000)⟩⟩, ⟨.polynomial 45, [34, 0, 13], ⟨379, false, (76089/200000)⟩⟩, ⟨.polynomial 46, [54, 13, 46], ⟨389, true, (365507/1000000)⟩⟩, ⟨.polynomial 48, [50, 8, 48], ⟨569, true, (315101/1000000)⟩⟩, ⟨.polynomial 49, [30, 9, 47], ⟨589, true, (177111/500000)⟩⟩]
def state45 : List Endpoint := [⟨589, true, (177111/500000)⟩, ⟨569, true, (315101/1000000)⟩, ⟨389, true, (365507/1000000)⟩, ⟨379, false, (76089/200000)⟩, ⟨347, true, (162089/500000)⟩, ⟨278, true, (176433/500000)⟩, ⟨235, true, (6572/15625)⟩, ⟨234, true, (31357/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [24, 56, 69, 28, 20], ⟨138, true, (9723/50000)⟩⟩, ⟨.polynomial 5, [5, 30, 61, 55, 40], ⟨479, true, (55303/500000)⟩⟩, ⟨.polynomial 53, [69, 2, 67, 55, 37], ⟨259, true, (266511/1000000)⟩⟩, ⟨.polynomial 54, [78, 66, 12, 27, 45], ⟨13, true, (99403/500000)⟩⟩, ⟨.polynomial 55, [0, 57, 75, 63, 51], ⟨139, true, (57677/500000)⟩⟩, ⟨.polynomial 56, [31, 56, 13, 63, 24], ⟨67, true, (94117/500000)⟩⟩, ⟨.polynomial 57, [28, 57, 11, 64, 25], ⟨267, true, (167017/1000000)⟩⟩, ⟨.polynomial 58, [11, 58, 65, 37, 26], ⟨467, true, (138259/1000000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (138259/1000000)⟩, ⟨267, true, (167017/1000000)⟩, ⟨67, true, (94117/500000)⟩, ⟨139, true, (57677/500000)⟩, ⟨13, true, (99403/500000)⟩, ⟨259, true, (266511/1000000)⟩, ⟨479, true, (55303/500000)⟩, ⟨138, true, (9723/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 10, [12, 56, 64, 6, 11], ⟨478, true, (80179/500000)⟩⟩, ⟨.polynomial 14, [69, 62, 4, 64, 45], ⟨149, true, (99961/1000000)⟩⟩, ⟨.polynomial 61, [5, 58, 12, 31, 13], ⟨189, true, (60419/500000)⟩⟩, ⟨.polynomial 17, [38, 17, 67, 78, 10, 77, 52], ⟨137, true, (60239/250000)⟩⟩, ⟨.polynomial 59, [68, 9, 60, 18, 14, 78, 53], ⟨379, true, (36179/200000)⟩⟩, ⟨.polynomial 62, [61, 76, 2, 17, 34, 74, 51], ⟨178, true, (138227/1000000)⟩⟩, ⟨.polynomial 60, [77, 64, 4, 72, 9, 6, 52], ⟨167, true, (110141/1000000)⟩⟩, ⟨.polynomial 63, [89, 66, 40, 85, 48, 72, 26], ⟨37, true, (11417/40000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (11417/40000)⟩, ⟨167, true, (110141/1000000)⟩, ⟨178, true, (138227/1000000)⟩, ⟨379, true, (36179/200000)⟩, ⟨137, true, (60239/250000)⟩, ⟨189, true, (60419/500000)⟩, ⟨149, true, (99961/1000000)⟩, ⟨478, true, (80179/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 26, [10, 86, 67], ⟨78, true, (187117/500000)⟩⟩, ⟨.polynomial 29, [10, 81, 68], ⟨278, true, (353017/1000000)⟩⟩, ⟨.polynomial 31, [80, 76, 10], ⟨347, true, (324259/1000000)⟩⟩, ⟨.polynomial 33, [10, 17, 67], ⟨489, true, (90991/250000)⟩⟩, ⟨.polynomial 64, [1, 60], ⟨357, true, (23929/250000)⟩⟩, ⟨.polynomial 65, [2, 39], ⟨345, true, (66009/500000)⟩⟩, ⟨.polynomial 36, [78, 40], ⟨358, true, (23973/125000)⟩⟩, ⟨.polynomial 37, [30], ⟨123, true, (31357/100000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (31357/100000)⟩, ⟨358, true, (23973/125000)⟩, ⟨345, true, (66009/500000)⟩, ⟨357, true, (23929/250000)⟩, ⟨489, true, (90991/250000)⟩, ⟨347, true, (324259/1000000)⟩, ⟨278, true, (353017/1000000)⟩, ⟨78, true, (187117/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨123, true, (31357/100000)⟩, ⟨358, true, (23973/125000)⟩, ⟨345, true, (66009/500000)⟩, ⟨357, true, (23929/250000)⟩, ⟨489, true, (90991/250000)⟩, ⟨347, true, (324259/1000000)⟩, ⟨278, true, (353017/1000000)⟩, ⟨78, true, (187117/500000)⟩, ⟨37, true, (11417/40000)⟩, ⟨167, true, (110141/1000000)⟩, ⟨178, true, (138227/1000000)⟩, ⟨379, true, (36179/200000)⟩, ⟨137, true, (60239/250000)⟩, ⟨189, true, (60419/500000)⟩, ⟨149, true, (99961/1000000)⟩, ⟨478, true, (80179/500000)⟩, ⟨467, true, (138259/1000000)⟩, ⟨13, true, (99403/500000)⟩, ⟨569, true, (315101/1000000)⟩, ⟨235, true, (6572/15625)⟩, ⟨14, true, (1401/4000)⟩, ⟨469, true, (43677/125000)⟩, ⟨56, true, (421983/1000000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨568, true, (65101/500000)⟩, ⟨57, true, (873/8000)⟩, ⟨145, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 25, 30, 33, 36, 39, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [2], ⟨135, false, (433991/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 25, 62, 23, 68, 20, 61], ⟨236, true, (1597/12500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [39, 25, 9, 27, 69, 21, 62], ⟨237, true, (232877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [40, 26, 10, 28, 65, 47, 16], ⟨179, true, (19293/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [39, 7, 61, 1, 39], ⟨237, false, (564273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [40, 8, 62, 2, 39, 33], ⟨378, false, (16283/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [38, 29, 12, 63, 42, 37, 58], ⟨347, false, (90583/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [39, 30, 13, 64, 42, 8], ⟨357, false, (39891/125000)⟩⟩]
def state49 : List Endpoint := [⟨357, false, (39891/125000)⟩, ⟨347, false, (90583/200000)⟩, ⟨378, false, (16283/50000)⟩, ⟨237, false, (564273/1000000)⟩, ⟨179, true, (19293/200000)⟩, ⟨237, true, (232877/1000000)⟩, ⟨236, true, (1597/12500)⟩, ⟨135, false, (433991/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [40, 31, 14, 65, 40], ⟨578, false, (369179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [39, 54, 21, 14, 60, 23], ⟨479, true, (110617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [3, 26, 59, 63, 61, 21], ⟨369, true, (179647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [40, 32, 0, 64, 41, 25], ⟨146, false, (285971/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,1, true⟩, [41, 33, 1, 65, 11, 38, 56], ⟨156, false, (126901/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 3, 24, 18, 30, 33, 75], ⟨17, true, (164441/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [8, 56, 62, 63, 79, 39, 77], ⟨56, true, (52749/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [9, 57, 63, 64, 23, 22], ⟨67, true, (188381/1000000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (188381/1000000)⟩, ⟨56, true, (52749/125000)⟩, ⟨17, true, (164441/1000000)⟩, ⟨156, false, (126901/200000)⟩, ⟨146, false, (285971/500000)⟩, ⟨369, true, (179647/1000000)⟩, ⟨479, true, (110617/1000000)⟩, ⟨578, false, (369179/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,5, true⟩, [10, 58, 64, 65, 35, 73, 72], ⟨256, true, (179093/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [11, 59, 65, 66, 14, 23], ⟨267, true, (41829/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [12, 60, 66, 67, 23, 33], ⟨467, true, (138393/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [13, 61, 67, 68, 70, 9, 23], ⟨469, true, (69913/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [14, 62, 68, 69, 48, 11], ⟨568, false, (67117/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 30, 2, 66, 67, 65, 39], ⟨579, true, (64557/500000)⟩⟩, ⟨.polynomial 40, [86, 8, 67], ⟨14, true, (350441/1000000)⟩⟩, ⟨.polynomial 41, [7, 84, 65], ⟨78, true, (374381/1000000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (374381/1000000)⟩, ⟨14, true, (350441/1000000)⟩, ⟨579, true, (64557/500000)⟩, ⟨568, false, (67117/250000)⟩, ⟨469, true, (69913/200000)⟩, ⟨467, true, (138393/1000000)⟩, ⟨267, true, (41829/250000)⟩, ⟨256, true, (179093/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 42, [22, 83, 77], ⟨234, true, (1961/6250)⟩⟩, ⟨.polynomial 0, [22, 82, 28], ⟨235, true, (421593/1000000)⟩⟩, ⟨.polynomial 43, [8, 81, 68], ⟨278, true, (88329/250000)⟩⟩, ⟨.polynomial 44, [80, 76, 8], ⟨347, true, (324393/1000000)⟩⟩, ⟨.polynomial 45, [57, 0, 18], ⟨379, false, (190093/500000)⟩⟩, ⟨.polynomial 46, [77, 18, 69], ⟨389, true, (365647/1000000)⟩⟩, ⟨.polynomial 48, [73, 8, 71], ⟨569, true, (157557/500000)⟩⟩, ⟨.polynomial 51, [31, 78, 91, 43, 26], ⟨138, true, (97377/500000)⟩⟩]
def state52 : List Endpoint := [⟨138, true, (97377/500000)⟩, ⟨569, true, (157557/500000)⟩, ⟨389, true, (365647/1000000)⟩, ⟨379, false, (190093/500000)⟩, ⟨347, true, (324393/1000000)⟩, ⟨278, true, (88329/250000)⟩, ⟨235, true, (421593/1000000)⟩, ⟨234, true, (1961/6250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 5, [4, 46, 83, 77, 62], ⟨479, true, (13829/125000)⟩⟩, ⟨.polynomial 67, [91, 2, 16, 77, 20], ⟨259, true, (266613/1000000)⟩⟩, ⟨.polynomial 54, [100, 88, 11, 34, 67], ⟨13, true, (6219/31250)⟩⟩, ⟨.polynomial 55, [0, 79, 97, 85, 73], ⟨139, true, (57691/500000)⟩⟩, ⟨.polynomial 56, [44, 78, 12, 85, 30], ⟨67, true, (188423/1000000)⟩⟩, ⟨.polynomial 57, [34, 79, 10, 86, 31], ⟨267, true, (167401/1000000)⟩⟩, ⟨.polynomial 58, [10, 80, 87, 53, 32], ⟨467, true, (2163/15625)⟩⟩, ⟨.polynomial 10, [11, 78, 86, 6, 10], ⟨478, true, (160539/1000000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (160539/1000000)⟩, ⟨467, true, (2163/15625)⟩, ⟨267, true, (167401/1000000)⟩, ⟨67, true, (188423/1000000)⟩, ⟨139, true, (57691/500000)⟩, ⟨13, true, (6219/31250)⟩, ⟨259, true, (266613/1000000)⟩, ⟨479, true, (13829/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨478, true, (160539/1000000)⟩, ⟨467, true, (2163/15625)⟩, ⟨267, true, (167401/1000000)⟩, ⟨67, true, (188423/1000000)⟩, ⟨139, true, (57691/500000)⟩, ⟨13, true, (6219/31250)⟩, ⟨259, true, (266613/1000000)⟩, ⟨479, true, (13829/125000)⟩, ⟨138, true, (97377/500000)⟩, ⟨569, true, (157557/500000)⟩, ⟨389, true, (365647/1000000)⟩, ⟨379, false, (190093/500000)⟩, ⟨347, true, (324393/1000000)⟩, ⟨235, true, (421593/1000000)⟩, ⟨234, true, (1961/6250)⟩, ⟨14, true, (350441/1000000)⟩, ⟨568, false, (67117/250000)⟩, ⟨469, true, (69913/200000)⟩, ⟨56, true, (52749/125000)⟩, ⟨357, false, (39891/125000)⟩, ⟨179, true, (19293/200000)⟩, ⟨357, true, (23929/250000)⟩, ⟨178, true, (138227/1000000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨568, true, (65101/500000)⟩, ⟨57, true, (873/8000)⟩, ⟨145, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 25, 32, 36, 43, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 14, [51, 44, 4, 46, 27], ⟨149, true, (19993/200000)⟩⟩, ⟨.polynomial 61, [5, 40, 11, 21, 12], ⟨189, true, (121/1000)⟩⟩, ⟨.polynomial 17, [24, 15, 49, 60, 10, 59, 34], ⟨137, true, (12063/50000)⟩⟩, ⟨.polynomial 59, [50, 9, 42, 16, 13, 60, 35], ⟨379, true, (90529/500000)⟩⟩, ⟨.polynomial 62, [43, 58, 2, 16, 24, 56, 33], ⟨178, true, (17291/125000)⟩⟩, ⟨.polynomial 60, [59, 46, 4, 54, 9, 6, 34], ⟨167, true, (110171/1000000)⟩⟩, ⟨.polynomial 63, [71, 48, 27, 67, 31, 54, 22], ⟨37, true, (285671/1000000)⟩⟩, ⟨.polynomial 26, [10, 68, 49], ⟨78, true, (374423/1000000)⟩⟩]
def state54 : List Endpoint := [⟨78, true, (374423/1000000)⟩, ⟨37, true, (285671/1000000)⟩, ⟨167, true, (110171/1000000)⟩, ⟨178, true, (17291/125000)⟩, ⟨379, true, (90529/500000)⟩, ⟨137, true, (12063/50000)⟩, ⟨189, true, (121/1000)⟩, ⟨149, true, (19993/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 29, [10, 63, 50], ⟨278, true, (353401/1000000)⟩⟩, ⟨.polynomial 31, [62, 58, 10], ⟨347, true, (20277/62500)⟩⟩, ⟨.polynomial 33, [10, 17, 49], ⟨489, true, (364171/1000000)⟩⟩, ⟨.polynomial 64, [1, 42], ⟨357, true, (95767/1000000)⟩⟩, ⟨.polynomial 65, [2, 31], ⟨345, true, (66243/500000)⟩⟩, ⟨.polynomial 36, [60, 32], ⟨358, true, (38393/200000)⟩⟩, ⟨.polynomial 37, [28], ⟨123, true, (1961/6250)⟩⟩, ⟨.polynomial 66, [2], ⟨135, false, (433757/500000)⟩⟩]
def state55 : List Endpoint := [⟨135, false, (433757/500000)⟩, ⟨123, true, (1961/6250)⟩, ⟨358, true, (38393/200000)⟩, ⟨345, true, (66243/500000)⟩, ⟨357, true, (95767/1000000)⟩, ⟨489, true, (364171/1000000)⟩, ⟨347, true, (20277/62500)⟩, ⟨278, true, (353401/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 40, 77, 34, 83, 29, 76], ⟨236, true, (25573/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 40, 9, 42, 84, 30, 77], ⟨237, true, (233369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [55, 41, 10, 43, 80, 62, 16], ⟨179, true, (48243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [54, 7, 76, 1, 54], ⟨237, false, (282111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [55, 8, 77, 2, 54, 48], ⟨378, false, (40707/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [53, 44, 12, 78, 57, 52, 73], ⟨347, false, (452783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [54, 45, 13, 79, 57, 8], ⟨357, false, (318753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [55, 46, 14, 80, 55], ⟨578, false, (73759/200000)⟩⟩]
def state56 : List Endpoint := [⟨578, false, (73759/200000)⟩, ⟨357, false, (318753/1000000)⟩, ⟨347, false, (452783/1000000)⟩, ⟨378, false, (40707/125000)⟩, ⟨237, false, (282111/500000)⟩, ⟨179, true, (48243/500000)⟩, ⟨237, true, (233369/1000000)⟩, ⟨236, true, (25573/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [54, 69, 21, 14, 75, 23], ⟨479, true, (55319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [3, 26, 74, 78, 76, 21], ⟨369, true, (179733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [55, 43, 0, 79, 56, 25], ⟨146, false, (571849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,1, true⟩, [56, 44, 1, 80, 11, 53, 71], ⟨156, false, (126827/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 3, 24, 18, 33, 43, 90], ⟨17, true, (32913/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [8, 71, 77, 78, 22, 21], ⟨67, true, (188507/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,5, true⟩, [9, 72, 78, 79, 43, 87, 86], ⟨256, true, (35847/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [10, 73, 79, 80, 13, 22], ⟨267, true, (10473/62500)⟩⟩]
def state57 : List Endpoint := [⟨267, true, (10473/62500)⟩, ⟨256, true, (35847/100000)⟩, ⟨67, true, (188507/1000000)⟩, ⟨17, true, (32913/200000)⟩, ⟨156, false, (126827/200000)⟩, ⟨146, false, (571849/1000000)⟩, ⟨369, true, (179733/1000000)⟩, ⟨479, true, (55319/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [11, 74, 80, 81, 22, 32], ⟨467, true, (2164/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [12, 75, 81, 82, 84, 8, 22], ⟨469, true, (87409/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 76, 82, 83, 62, 10], ⟨568, false, (268357/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 29, 2, 80, 81, 79, 44], ⟨579, true, (64561/500000)⟩⟩, ⟨.polynomial 40, [100, 7, 81], ⟨14, true, (70113/200000)⟩⟩, ⟨.polynomial 41, [7, 98, 79], ⟨78, true, (374507/1000000)⟩⟩, ⟨.polynomial 42, [21, 97, 91], ⟨234, true, (62773/200000)⟩⟩, ⟨.polynomial 0, [21, 96, 27], ⟨235, true, (52767/125000)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (52767/125000)⟩, ⟨234, true, (62773/200000)⟩, ⟨78, true, (374507/1000000)⟩, ⟨14, true, (70113/200000)⟩, ⟨579, true, (64561/500000)⟩, ⟨568, false, (268357/1000000)⟩, ⟨469, true, (87409/250000)⟩, ⟨467, true, (2164/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨235, true, (52767/125000)⟩, ⟨234, true, (62773/200000)⟩, ⟨78, true, (374507/1000000)⟩, ⟨14, true, (70113/200000)⟩, ⟨579, true, (64561/500000)⟩, ⟨568, false, (268357/1000000)⟩, ⟨469, true, (87409/250000)⟩, ⟨467, true, (2164/15625)⟩, ⟨267, true, (10473/62500)⟩, ⟨256, true, (35847/100000)⟩, ⟨156, false, (126827/200000)⟩, ⟨369, true, (179733/1000000)⟩, ⟨479, true, (55319/500000)⟩, ⟨357, false, (318753/1000000)⟩, ⟨378, false, (40707/125000)⟩, ⟨237, false, (282111/500000)⟩, ⟨179, true, (48243/500000)⟩, ⟨237, true, (233369/1000000)⟩, ⟨123, true, (1961/6250)⟩, ⟨357, true, (95767/1000000)⟩, ⟨37, true, (285671/1000000)⟩, ⟨178, true, (17291/125000)⟩, ⟨137, true, (12063/50000)⟩, ⟨149, true, (19993/200000)⟩, ⟨478, true, (160539/1000000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨57, true, (873/8000)⟩, ⟨145, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 17, 19, 20, 21, 22, 25, 28, 33, 35, 37, 39, 40, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [8, 56, 43], ⟨278, true, (11049/31250)⟩⟩, ⟨.polynomial 44, [55, 51, 8], ⟨347, true, (20281/62500)⟩⟩, ⟨.polynomial 45, [32, 0, 14], ⟨379, false, (190031/500000)⟩⟩, ⟨.polynomial 46, [52, 14, 44], ⟨389, true, (365733/1000000)⟩⟩, ⟨.polynomial 48, [48, 8, 46], ⟨569, true, (157561/500000)⟩⟩, ⟨.polynomial 51, [23, 53, 65, 27, 20], ⟨138, true, (48729/250000)⟩⟩, ⟨.polynomial 5, [4, 29, 58, 52, 37], ⟨479, true, (22129/200000)⟩⟩, ⟨.polynomial 67, [66, 2, 16, 52, 17], ⟨259, true, (4169/15625)⟩⟩]
def state59 : List Endpoint := [⟨259, true, (4169/15625)⟩, ⟨479, true, (22129/200000)⟩, ⟨138, true, (48729/250000)⟩, ⟨569, true, (157561/500000)⟩, ⟨389, true, (365733/1000000)⟩, ⟨379, false, (190031/500000)⟩, ⟨347, true, (20281/62500)⟩, ⟨278, true, (11049/31250)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 54, [74, 63, 11, 26, 42], ⟨13, true, (24891/125000)⟩⟩, ⟨.polynomial 55, [0, 54, 71, 60, 48], ⟨139, true, (115399/1000000)⟩⟩, ⟨.polynomial 56, [30, 53, 12, 60, 24], ⟨67, true, (188531/1000000)⟩⟩, ⟨.polynomial 57, [28, 54, 10, 61, 25], ⟨267, true, (33523/200000)⟩⟩, ⟨.polynomial 58, [10, 55, 62, 36, 26], ⟨467, true, (27703/200000)⟩⟩, ⟨.polynomial 10, [11, 53, 61, 6, 10], ⟨478, true, (80313/500000)⟩⟩, ⟨.polynomial 14, [66, 59, 4, 61, 42], ⟨149, true, (99967/1000000)⟩⟩, ⟨.polynomial 61, [5, 55, 11, 31, 12], ⟨189, true, (60543/500000)⟩⟩]
def state60 : List Endpoint := [⟨189, true, (60543/500000)⟩, ⟨149, true, (99967/1000000)⟩, ⟨478, true, (80313/500000)⟩, ⟨467, true, (27703/200000)⟩, ⟨267, true, (33523/200000)⟩, ⟨67, true, (188531/1000000)⟩, ⟨139, true, (115399/1000000)⟩, ⟨13, true, (24891/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 17, [37, 16, 64, 75, 10, 74, 49], ⟨137, true, (120711/500000)⟩⟩, ⟨.polynomial 59, [65, 9, 57, 17, 13, 75, 50], ⟨379, true, (181199/1000000)⟩⟩, ⟨.polynomial 60, [73, 60, 3, 68, 8, 5, 48], ⟨167, true, (55093/500000)⟩⟩, ⟨.polynomial 63, [84, 62, 38, 80, 45, 68, 24], ⟨37, true, (285807/1000000)⟩⟩, ⟨.polynomial 26, [9, 81, 63], ⟨78, true, (374531/1000000)⟩⟩, ⟨.polynomial 29, [9, 77, 64], ⟨278, true, (70723/200000)⟩⟩, ⟨.polynomial 31, [76, 72, 9], ⟨347, true, (64903/200000)⟩⟩, ⟨.polynomial 64, [0, 55], ⟨357, true, (5987/62500)⟩⟩]
def state61 : List Endpoint := [⟨357, true, (5987/62500)⟩, ⟨347, true, (64903/200000)⟩, ⟨278, true, (70723/200000)⟩, ⟨78, true, (374531/1000000)⟩, ⟨37, true, (285807/1000000)⟩, ⟨167, true, (55093/500000)⟩, ⟨379, true, (181199/1000000)⟩, ⟨137, true, (120711/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨357, true, (5987/62500)⟩, ⟨347, true, (64903/200000)⟩, ⟨278, true, (70723/200000)⟩, ⟨78, true, (374531/1000000)⟩, ⟨37, true, (285807/1000000)⟩, ⟨167, true, (55093/500000)⟩, ⟨379, true, (181199/1000000)⟩, ⟨137, true, (120711/500000)⟩, ⟨189, true, (60543/500000)⟩, ⟨149, true, (99967/1000000)⟩, ⟨478, true, (80313/500000)⟩, ⟨467, true, (27703/200000)⟩, ⟨13, true, (24891/125000)⟩, ⟨569, true, (157561/500000)⟩, ⟨235, true, (52767/125000)⟩, ⟨234, true, (62773/200000)⟩, ⟨14, true, (70113/200000)⟩, ⟨469, true, (87409/250000)⟩, ⟨357, false, (318753/1000000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨57, true, (873/8000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (20123019/62750000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 19, 24, 25, 27, 30, 37, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [1, 18], ⟨345, true, (66373/500000)⟩⟩, ⟨.polynomial 37, [16], ⟨123, true, (62773/200000)⟩⟩, ⟨.polynomial 66, [1], ⟨135, false, (433627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [34, 22, 6, 23, 62, 17, 56], ⟨237, true, (233641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [35, 23, 7, 24, 59, 42, 12], ⟨179, true, (6031/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [34, 5, 56, 1, 33, 27], ⟨378, false, (162827/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [32, 25, 8, 57, 36, 31, 52], ⟨347, false, (45271/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [31, 46, 14, 8, 52, 16], ⟨479, true, (13831/125000)⟩⟩]
def state62 : List Endpoint := [⟨479, true, (13831/125000)⟩, ⟨347, false, (45271/100000)⟩, ⟨378, false, (162827/500000)⟩, ⟨179, true, (6031/62500)⟩, ⟨237, true, (233641/1000000)⟩, ⟨135, false, (433627/500000)⟩, ⟨123, true, (62773/200000)⟩, ⟨345, true, (66373/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [1, 19, 51, 55, 53, 14], ⟨369, true, (179791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [32, 26, 0, 56, 33, 18], ⟨146, false, (571787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,1, true⟩, [33, 27, 1, 57, 7, 31, 48], ⟨156, false, (316961/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 3, 17, 12, 23, 27, 66], ⟨17, true, (32931/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [6, 48, 54, 55, 16, 15], ⟨67, true, (94289/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,5, true⟩, [7, 49, 55, 56, 27, 64, 63], ⟨256, true, (358627/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [8, 50, 56, 57, 10, 16], ⟨267, true, (41927/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [9, 51, 57, 58, 16, 25], ⟨467, true, (69273/500000)⟩⟩]
def state63 : List Endpoint := [⟨467, true, (69273/500000)⟩, ⟨267, true, (41927/250000)⟩, ⟨256, true, (358627/1000000)⟩, ⟨67, true, (94289/500000)⟩, ⟨17, true, (32931/200000)⟩, ⟨156, false, (316961/500000)⟩, ⟨146, false, (571787/1000000)⟩, ⟨369, true, (179791/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 21, 0, 55, 56, 54, 29], ⟨579, true, (129127/1000000)⟩⟩, ⟨.polynomial 40, [74, 5, 56], ⟨14, true, (70131/200000)⟩⟩, ⟨.polynomial 41, [5, 72, 54], ⟨78, true, (187289/500000)⟩⟩, ⟨.polynomial 0, [15, 70, 19], ⟨235, true, (422433/1000000)⟩⟩, ⟨.polynomial 43, [5, 69, 56], ⟨278, true, (88427/250000)⟩⟩, ⟨.polynomial 44, [68, 64, 5], ⟨347, true, (162273/500000)⟩⟩, ⟨.polynomial 45, [45, 0, 14], ⟨379, false, (190001/500000)⟩⟩, ⟨.polynomial 46, [65, 14, 57], ⟨389, true, (365791/1000000)⟩⟩]
def state64 : List Endpoint := [⟨389, true, (365791/1000000)⟩, ⟨379, false, (190001/500000)⟩, ⟨347, true, (162273/500000)⟩, ⟨278, true, (88427/250000)⟩, ⟨235, true, (422433/1000000)⟩, ⟨78, true, (187289/500000)⟩, ⟨14, true, (70131/200000)⟩, ⟨579, true, (129127/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨389, true, (365791/1000000)⟩, ⟨379, false, (190001/500000)⟩, ⟨347, true, (162273/500000)⟩, ⟨278, true, (88427/250000)⟩, ⟨235, true, (422433/1000000)⟩, ⟨78, true, (187289/500000)⟩, ⟨14, true, (70131/200000)⟩, ⟨579, true, (129127/1000000)⟩, ⟨256, true, (358627/1000000)⟩, ⟨156, false, (316961/500000)⟩, ⟨378, false, (162827/500000)⟩, ⟨179, true, (6031/62500)⟩, ⟨237, true, (233641/1000000)⟩, ⟨123, true, (62773/200000)⟩, ⟨37, true, (285807/1000000)⟩, ⟨149, true, (99967/1000000)⟩, ⟨478, true, (80313/500000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (108214805383579/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 18, 19, 20, 22, 28, 33, 34, 43, 47, 48, 49, 50, 51, 54, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 48, [28, 7, 26], ⟨569, true, (315127/1000000)⟩⟩, ⟨.polynomial 5, [3, 16, 36, 31, 20], ⟨479, true, (27663/250000)⟩⟩, ⟨.polynomial 67, [44, 1, 10, 31, 11], ⟨259, true, (66733/250000)⟩⟩, ⟨.polynomial 54, [50, 41, 9, 16, 25], ⟨13, true, (199203/1000000)⟩⟩, ⟨.polynomial 55, [0, 33, 49, 38, 28], ⟨139, true, (11541/100000)⟩⟩, ⟨.polynomial 56, [19, 32, 10, 38, 15], ⟨67, true, (11787/62500)⟩⟩, ⟨.polynomial 57, [18, 33, 9, 39, 16], ⟨267, true, (83867/500000)⟩⟩, ⟨.polynomial 58, [9, 34, 40, 23, 17], ⟨467, true, (27711/200000)⟩⟩]
def state65 : List Endpoint := [⟨467, true, (27711/200000)⟩, ⟨267, true, (83867/500000)⟩, ⟨67, true, (11787/62500)⟩, ⟨139, true, (11541/100000)⟩, ⟨13, true, (199203/1000000)⟩, ⟨259, true, (66733/250000)⟩, ⟨479, true, (27663/250000)⟩, ⟨569, true, (315127/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 10, [10, 33, 39, 6, 9], ⟨478, true, (160669/1000000)⟩⟩, ⟨.polynomial 61, [4, 34, 9, 20, 10], ⟨189, true, (30283/250000)⟩⟩, ⟨.polynomial 59, [41, 7, 35, 14, 10, 51, 31], ⟨379, true, (1133/6250)⟩⟩, ⟨.polynomial 62, [36, 49, 1, 13, 22, 47, 29], ⟨178, true, (138407/1000000)⟩⟩, ⟨.polynomial 26, [6, 56, 39], ⟨78, true, (5853/15625)⟩⟩, ⟨.polynomial 29, [6, 52, 40], ⟨278, true, (176867/500000)⟩⟩, ⟨.polynomial 31, [51, 47, 6], ⟨347, true, (64911/200000)⟩⟩, ⟨.polynomial 68, [45, 6, 3], ⟨148, true, (98019/250000)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (98019/250000)⟩, ⟨347, true, (64911/200000)⟩, ⟨278, true, (176867/500000)⟩, ⟨78, true, (5853/15625)⟩, ⟨178, true, (138407/1000000)⟩, ⟨379, true, (1133/6250)⟩, ⟨189, true, (30283/250000)⟩, ⟨478, true, (160669/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨148, true, (98019/250000)⟩, ⟨347, true, (64911/200000)⟩, ⟨278, true, (176867/500000)⟩, ⟨78, true, (5853/15625)⟩, ⟨379, true, (1133/6250)⟩, ⟨467, true, (27711/200000)⟩, ⟨235, true, (422433/1000000)⟩, ⟨378, false, (162827/500000)⟩, ⟨578, true, (132121/1000000)⟩, ⟨345, false, (380177/1000000)⟩, ⟨258, false, (51358157237/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 5, 8, 20, 26, 33, 36, 37, 39, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [10, 8, 2, 23, 11, 9, 19], ⟨347, false, (452669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [0, 6, 18, 21, 19, 5], ⟨369, true, (11239/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,5, true⟩, [9, 14, 18, 19, 8, 25, 24], ⟨256, true, (44839/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [10, 15, 19, 20, 2, 22], ⟨346, false, (33513/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,1, false⟩, [11, 16, 20, 21, 25, 18, 4], ⟨146, true, (175021/500000)⟩⟩]
def state67 : List Endpoint := [⟨146, true, (175021/500000)⟩, ⟨346, false, (33513/200000)⟩, ⟨256, true, (44839/125000)⟩, ⟨369, true, (11239/62500)⟩, ⟨347, false, (452669/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-422433/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((33513/200000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-64911/200000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-11239/62500),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-1133/6250),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-175021/500000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-5853/15625),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-44839/125000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor19 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor21 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,8,4,7) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (422433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((422433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (33513/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((33513/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (64911/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((64911/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (11239/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((11239/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (1133/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((1133/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (175021/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((175021/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (5853/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((5853/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (44839/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((44839/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,7) [6] false (by decide +kernel)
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

def terminalBox : Box := [((75373/500000),(412239/1000000)), ((67969/500000),(44009/200000)), ((743499/1000000),(186169/250000)), ((690447/1000000),(69097/100000)), ((326459/500000),(130819/200000)), ((653187/1000000),(834879/1000000)), ((167953/250000),(32847/40000)), ((114439/500000),(92061/200000)), ((55469/100000),(277369/500000)), ((650233/1000000),(162689/250000)), ((58941/62500),1), ((75373/500000),(173541/500000)), ((67969/500000),(225597/1000000)), ((203357/250000),1)]

def box0 : Box := [((31/251),(524323/1000000)), ((31/251),(13089/50000)), ((619823/1000000),(220/251)), ((632303/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((110653/250000),(34061/40000)), ((106501/500000),(287897/500000)), ((319203/1000000),(656117/1000000)), ((229841/500000),(156699/200000)), ((219701/250000),1), ((31/251),(367697/1000000)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(26121/62500)⟩, ⟨1,1,false,(227031/500000)⟩, ⟨2,1,false,(13089/50000)⟩, ⟨2,10,true,(219701/250000)⟩, ⟨2,11,false,(367697/1000000)⟩, ⟨3,3,true,(632303/1000000)⟩, ⟨3,12,false,(13089/50000)⟩, ⟨4,13,true,(779497/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(524323/1000000)), ((31/251),(13089/50000)), ((619823/1000000),(220/251)), ((632303/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((241949/500000),(34061/40000)), ((43301/200000),(526453/1000000)), ((444653/1000000),(19269/31250)), ((498097/1000000),(156699/200000)), ((219701/250000),1), ((31/251),(367697/1000000)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup1 : List Cut := [⟨5,6,true,(120721/250000)⟩, ⟨6,8,false,(19269/31250)⟩, ⟨7,6,true,(241949/500000)⟩, ⟨8,8,true,(88051/250000)⟩, ⟨9,7,false,(526453/1000000)⟩, ⟨10,7,true,(43301/200000)⟩, ⟨11,8,true,(444653/1000000)⟩, ⟨12,9,true,(498097/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(260617/500000)), ((31/251),(260021/1000000)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((589673/1000000),(34061/40000)), ((43301/200000),(526453/1000000)), ((444653/1000000),(19269/31250)), ((256889/500000),(156699/200000)), ((176069/200000),1), ((31/251),(367697/1000000)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(589673/1000000)⟩, ⟨14,5,true,(632303/1000000)⟩, ⟨15,0,false,(260617/500000)⟩, ⟨16,4,true,(632303/1000000)⟩, ⟨17,9,true,(256889/500000)⟩, ⟨18,2,true,(632303/1000000)⟩, ⟨2,1,false,(260021/1000000)⟩, ⟨2,10,true,(176069/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(260617/500000)), ((31/251),(260021/1000000)), ((632303/1000000),(812133/1000000)), ((320661/500000),(220/251)), ((632303/1000000),(220/251)), ((632303/1000000),(220/251)), ((589673/1000000),(211143/250000)), ((43301/200000),(526453/1000000)), ((444653/1000000),(19269/31250)), ((575729/1000000),(156699/200000)), ((451247/500000),1), ((31/251),(179339/500000)), ((31/251),(260021/1000000)), ((790219/1000000),1)]
def cutGroup3 : List Cut := [⟨2,11,false,(179339/500000)⟩, ⟨3,3,true,(320661/500000)⟩, ⟨3,12,false,(260021/1000000)⟩, ⟨4,13,true,(790219/1000000)⟩, ⟨19,6,false,(211143/250000)⟩, ⟨20,2,false,(812133/1000000)⟩, ⟨20,9,true,(575729/1000000)⟩, ⟨20,10,true,(451247/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((135051/1000000),(260617/500000)), ((31/251),(260021/1000000)), ((632303/1000000),(812133/1000000)), ((320661/500000),(220/251)), ((632303/1000000),(403297/500000)), ((320661/500000),(220/251)), ((77781/125000),(211143/250000)), ((43301/200000),(526453/1000000)), ((101887/200000),(609779/1000000)), ((575729/1000000),(772947/1000000)), ((451247/500000),1), ((135051/1000000),(179339/500000)), ((31/251),(260021/1000000)), ((790219/1000000),1)]
def cutGroup4 : List Cut := [⟨6,8,false,(609779/1000000)⟩, ⟨21,6,true,(77781/125000)⟩, ⟨11,4,false,(403297/500000)⟩, ⟨11,8,true,(101887/200000)⟩, ⟨11,9,false,(772947/1000000)⟩, ⟨14,5,true,(320661/500000)⟩, ⟨22,0,true,(135051/1000000)⟩, ⟨23,11,true,(135051/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((135051/1000000),(506191/1000000)), ((63803/500000),(260021/1000000)), ((632303/1000000),(812133/1000000)), ((320661/500000),(403297/500000)), ((320661/500000),(403297/500000)), ((320661/500000),(431927/500000)), ((77781/125000),(211143/250000)), ((43301/200000),(526453/1000000)), ((101887/200000),(118087/200000)), ((575729/1000000),(772947/1000000)), ((451247/500000),1), ((135051/1000000),(179339/500000)), ((63803/500000),(260021/1000000)), ((790219/1000000),1)]
def cutGroup5 : List Cut := [⟨24,3,false,(431927/500000)⟩, ⟨25,5,false,(431927/500000)⟩, ⟨15,0,false,(506191/1000000)⟩, ⟨15,12,true,(63803/500000)⟩, ⟨26,1,true,(63803/500000)⟩, ⟨16,3,false,(403297/500000)⟩, ⟨16,4,true,(320661/500000)⟩, ⟨27,8,false,(118087/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6793/50000),(506191/1000000)), ((31937/250000),(253269/1000000)), ((320661/500000),(812133/1000000)), ((326459/500000),(403297/500000)), ((320661/500000),(403297/500000)), ((320661/500000),(431927/500000)), ((77781/125000),(211143/250000)), ((43301/200000),(526453/1000000)), ((101887/200000),(118087/200000)), ((575729/1000000),(772947/1000000)), ((451247/500000),1), ((8493/62500),(173541/500000)), ((31937/250000),(260021/1000000)), ((790219/1000000),1)]
def cutGroup6 : List Cut := [⟨18,2,true,(320661/500000)⟩, ⟨28,0,true,(6793/50000)⟩, ⟨29,1,true,(31937/250000)⟩, ⟨30,12,true,(31937/250000)⟩, ⟨31,11,true,(8493/62500)⟩, ⟨2,1,false,(253269/1000000)⟩, ⟨2,11,false,(173541/500000)⟩, ⟨3,3,true,(326459/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6793/50000),(506191/1000000)), ((31937/250000),(253269/1000000)), ((320661/500000),(186169/250000)), ((326459/500000),(403297/500000)), ((320661/500000),(403297/500000)), ((320661/500000),(863003/1000000)), ((77781/125000),(32847/40000)), ((43301/200000),(526453/1000000)), ((101887/200000),(586973/1000000)), ((650233/1000000),(772947/1000000)), ((58941/62500),1), ((8493/62500),(173541/500000)), ((31937/250000),(225597/1000000)), ((203357/250000),1)]
def cutGroup7 : List Cut := [⟨3,12,false,(225597/1000000)⟩, ⟨4,5,false,(863003/1000000)⟩, ⟨4,13,true,(203357/250000)⟩, ⟨19,6,false,(32847/40000)⟩, ⟨20,2,false,(186169/250000)⟩, ⟨20,9,true,(650233/1000000)⟩, ⟨20,10,true,(58941/62500)⟩, ⟨6,8,false,(586973/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((6793/50000),(506191/1000000)), ((31937/250000),(44009/200000)), ((320661/500000),(186169/250000)), ((326459/500000),(403297/500000)), ((320661/500000),(69097/100000)), ((653187/1000000),(863003/1000000)), ((167953/250000),(32847/40000)), ((114439/500000),(92061/200000)), ((55469/100000),(586973/1000000)), ((650233/1000000),(741267/1000000)), ((58941/62500),1), ((8493/62500),(173541/500000)), ((31937/250000),(225597/1000000)), ((203357/250000),1)]
def cutGroup8 : List Cut := [⟨21,6,true,(167953/250000)⟩, ⟨32,7,false,(92061/200000)⟩, ⟨33,5,true,(653187/1000000)⟩, ⟨33,9,false,(741267/1000000)⟩, ⟨10,7,true,(114439/500000)⟩, ⟨11,1,false,(44009/200000)⟩, ⟨11,4,false,(69097/100000)⟩, ⟨11,8,true,(55469/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((75373/500000),(412239/1000000)), ((67969/500000),(44009/200000)), ((320661/500000),(186169/250000)), ((326459/500000),(403297/500000)), ((320661/500000),(69097/100000)), ((653187/1000000),(834879/1000000)), ((167953/250000),(32847/40000)), ((114439/500000),(92061/200000)), ((55469/100000),(586973/1000000)), ((650233/1000000),(178273/250000)), ((58941/62500),1), ((75373/500000),(173541/500000)), ((67969/500000),(225597/1000000)), ((203357/250000),1)]
def cutGroup9 : List Cut := [⟨11,9,false,(178273/250000)⟩, ⟨22,0,true,(75373/500000)⟩, ⟨23,11,true,(75373/500000)⟩, ⟨25,5,false,(834879/1000000)⟩, ⟨15,0,false,(5283/12500)⟩, ⟨15,12,true,(67969/500000)⟩, ⟨26,0,false,(412239/1000000)⟩, ⟨26,1,true,(67969/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨16,3,false,(69097/100000)⟩, ⟨16,4,true,(326459/500000)⟩, ⟨27,2,true,(743499/1000000)⟩, ⟨27,3,true,(690447/1000000)⟩, ⟨27,4,false,(130819/200000)⟩, ⟨27,8,false,(277369/500000)⟩, ⟨27,9,false,(162689/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  exact coordinate_false p hbox hs hstate67


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRppmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmpmmm
