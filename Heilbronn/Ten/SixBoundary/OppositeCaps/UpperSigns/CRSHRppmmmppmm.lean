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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmppm

/-! The scalar contradiction of the CR/SH route Rppmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-21653714008759/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,6,9) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((143942007/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3062099/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2659618017669/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((1265534327/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-122320934641/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((403224086153/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨145, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (26009136967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26009136967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((232507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((232507/500000))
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
    cap_seed hs (3,5,8) false (58426137/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((58426137/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (7270261383/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((7270261383/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (26009136967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26009136967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (104082111/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((104082111/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26009136967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26009136967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3092567431621/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3092567431621/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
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
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8354738617/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8354738617/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (67073863/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-67073863/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21547838481427/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21547838481427/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 5 1 7 8
def clause : Clause := [[(-1,[157, 389]), (-1,[178, 359]), (1,[578, 139]), (-1,[158, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,7,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,1,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(-1,[257, 139]), (-1,[579, 123]), (1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 9 2 5 7 8
def clause : Clause := [[(-1,[257, 389]), (1,[578, 239]), (-1,[278, 359]), (-1,[258, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(1,[237, 457]), (-1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 8 9 2 5 1 7
def clause : Clause := [[(-1,[125, 789]), (1,[157, 289]), (-1,[127, 589]), (-1,[257, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 7 2 5 8 9
def clause : Clause := [[(-1,[258, 679]), (-1,[589, 267]), (1,[289, 567]), (-1,[259, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [[(-1,[235, 167]), (1,[135, 267]), (-1,[125, 367]), (-1,[123, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    signed_clause hs C84.terms (by
      have h := p.upper_area.2
      norm_num [C84.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 46, 30], ⟨137, false, (63/125)⟩⟩, ⟨.polynomial 1, [90, 66, 87, 70, 28], ⟨123, true, (109711/1000000)⟩⟩, ⟨.polynomial 2, [65, 55, 64, 56, 19], ⟨157, true, (54241/500000)⟩⟩, ⟨.polynomial 3, [69, 38, 66, 44, 6], ⟨259, true, (31131/250000)⟩⟩, ⟨.polynomial 4, [64, 39, 58, 45, 7], ⟨359, true, (131637/1000000)⟩⟩, ⟨.polynomial 5, [91, 64, 83, 3, 18], ⟨13, true, (108559/1000000)⟩⟩, ⟨.polynomial 6, [0, 45, 84, 58, 14], ⟨18, true, (24673/200000)⟩⟩, ⟨.polynomial 7, [66, 42, 58, 51, 14], ⟨149, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨18, true, (24673/200000)⟩, ⟨13, true, (108559/1000000)⟩, ⟨359, true, (131637/1000000)⟩, ⟨259, true, (31131/250000)⟩, ⟨157, true, (54241/500000)⟩, ⟨123, true, (109711/1000000)⟩, ⟨137, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 85, 61, 96, 70, 91, 30], ⟨237, true, (112887/1000000)⟩⟩, ⟨.polynomial 9, [92, 71, 66, 96, 86, 77, 23], ⟨37, true, (10143/62500)⟩⟩, ⟨.polynomial 10, [88, 72, 50, 97, 87, 73, 24], ⟨17, true, (112923/1000000)⟩⟩, ⟨.polynomial 11, [68, 7, 57, 77, 66, 73, 28], ⟨479, true, (7191/62500)⟩⟩, ⟨.polynomial 12, [43, 80, 59, 75, 64, 74, 23], ⟨137, true, (178969/1000000)⟩⟩, ⟨.polynomial 12, [44, 81, 60, 76, 65, 75, 12], ⟨258, true, (146597/500000)⟩⟩, ⟨.polynomial 13, [1, 10, 60, 77, 65, 76, 31], ⟨179, true, (106497/1000000)⟩⟩, ⟨.polynomial 14, [62, 11, 60, 77, 61, 1, 32], ⟨789, true, (116809/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (116809/1000000)⟩, ⟨179, true, (106497/1000000)⟩, ⟨258, true, (146597/500000)⟩, ⟨137, true, (178969/1000000)⟩, ⟨479, true, (7191/62500)⟩, ⟨17, true, (112923/1000000)⟩, ⟨37, true, (10143/62500)⟩, ⟨237, true, (112887/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [90, 72, 87, 75, 9, 74, 42], ⟨168, true, (10087/100000)⟩⟩, ⟨.polynomial 16, [61, 63, 52, 74, 58, 4, 19], ⟨357, true, (116291/1000000)⟩⟩, ⟨.polynomial 17, [58, 63, 49, 73, 57, 64, 22], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 18, [16, 64, 50, 14, 55, 65, 23], ⟨578, true, (99211/1000000)⟩⟩, ⟨.polynomial 19, [109, 63, 88, 97, 107, 77, 45], ⟨247, true, (94961/1000000)⟩⟩, ⟨.polynomial 20, [79, 50, 69, 60, 76, 4, 26], ⟨469, true, (23199/200000)⟩⟩, ⟨.polynomial 21, [91, 54, 87, 72, 20, 60, 30], ⟨267, true, (12251/125000)⟩⟩, ⟨.polynomial 22, [83, 94, 102, 72, 105, 60, 49], ⟨568, true, (103817/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (103817/1000000)⟩, ⟨267, true, (12251/125000)⟩, ⟨469, true, (23199/200000)⟩, ⟨247, true, (94961/1000000)⟩, ⟨578, true, (99211/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨357, true, (116291/1000000)⟩, ⟨168, true, (10087/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 95, 102, 73, 18, 61, 50], ⟨168, true, (119839/1000000)⟩⟩, ⟨.polynomial 24, [108, 56, 103, 72, 19, 6, 33], ⟨78, true, (139217/1000000)⟩⟩, ⟨.polynomial 25, [95, 57, 91, 73, 24, 7, 34], ⟨278, true, (214017/1000000)⟩⟩, ⟨.polynomial 26, [17, 97, 73], ⟨39, true, (5442/15625)⟩⟩, ⟨.polynomial 27, [105, 17, 68], ⟨14, true, (298923/1000000)⟩⟩, ⟨.polynomial 28, [106, 99, 17], ⟨49, true, (4704/15625)⟩⟩, ⟨.polynomial 29, [4, 100, 14], ⟨89, true, (174513/500000)⟩⟩, ⟨.polynomial 30, [22, 93, 13], ⟨235, true, (161089/500000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (161089/500000)⟩, ⟨89, true, (174513/500000)⟩, ⟨49, true, (4704/15625)⟩, ⟨14, true, (298923/1000000)⟩, ⟨39, true, (5442/15625)⟩, ⟨278, true, (214017/1000000)⟩, ⟨78, true, (139217/1000000)⟩, ⟨168, true, (119839/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [49, 23, 94], ⟨357, false, (273551/500000)⟩⟩, ⟨.polynomial 31, [12, 95, 76], ⟨245, true, (280961/1000000)⟩⟩, ⟨.polynomial 32, [96, 11, 68], ⟨256, true, (35501/125000)⟩⟩, ⟨.polynomial 33, [97, 8, 15], ⟨258, true, (101557/250000)⟩⟩, ⟨.polynomial 34, [44, 93, 23], ⟨147, false, (209263/500000)⟩⟩, ⟨.polynomial 35, [95, 85, 15], ⟨349, true, (60399/200000)⟩⟩, ⟨.polynomial 36, [25, 84, 23], ⟨139, true, (189233/500000)⟩⟩, ⟨.polynomial 37, [79, 20, 70], ⟨148, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨139, true, (189233/500000)⟩, ⟨349, true, (60399/200000)⟩, ⟨147, false, (209263/500000)⟩, ⟨258, true, (101557/250000)⟩, ⟨256, true, (35501/125000)⟩, ⟨245, true, (280961/1000000)⟩, ⟨357, false, (273551/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨139, true, (189233/500000)⟩, ⟨349, true, (60399/200000)⟩, ⟨147, false, (209263/500000)⟩, ⟨258, true, (101557/250000)⟩, ⟨256, true, (35501/125000)⟩, ⟨245, true, (280961/1000000)⟩, ⟨357, false, (273551/500000)⟩, ⟨235, true, (161089/500000)⟩, ⟨89, true, (174513/500000)⟩, ⟨49, true, (4704/15625)⟩, ⟨14, true, (298923/1000000)⟩, ⟨39, true, (5442/15625)⟩, ⟨278, true, (214017/1000000)⟩, ⟨168, true, (119839/1000000)⟩, ⟨568, true, (103817/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨137, true, (178969/1000000)⟩, ⟨479, true, (7191/62500)⟩, ⟨17, true, (112923/1000000)⟩, ⟨37, true, (10143/62500)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (108559/1000000)⟩, ⟨359, true, (131637/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 27, 28, 29, 30, 32, 34, 35, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 73, 75, 77, 80, 81, 82, 85, 86, 87, 88, 89, 90, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [66, 41], ⟨247, true, (49501/500000)⟩⟩, ⟨.polynomial 39, [2, 39], ⟨129, true, (24973/250000)⟩⟩, ⟨.polynomial 40, [13, 47], ⟨15, true, (107133/1000000)⟩⟩, ⟨.polynomial 41, [63, 10], ⟨358, true, (12979/100000)⟩⟩, ⟨.polynomial 42, [70, 36], ⟨357, true, (1521/10000)⟩⟩, ⟨.polynomial 43, [5, 29], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 44, [82], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 45, [75], ⟨145, false, (153/500)⟩⟩]
def state5 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨358, true, (12979/100000)⟩, ⟨15, true, (107133/1000000)⟩, ⟨129, true, (24973/250000)⟩, ⟨247, true, (49501/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [55, 70, 86, 94, 54, 50], ⟨69, false, (725379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,9, false⟩, [56, 71, 87, 95, 98, 47, 42], ⟨269, false, (173929/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [57, 72, 88, 96, 94, 79, 67], ⟨456, true, (128809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 73, 89, 97, 94, 77, 27], ⟨467, true, (397/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [59, 74, 90, 98, 22, 14, 6], ⟨469, true, (82417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 75, 91, 99, 32, 30, 64], ⟨167, true, (55257/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [61, 76, 92, 100, 23, 72], ⟨689, true, (103873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [61, 74, 92, 35, 99, 84, 71], ⟨457, true, (116989/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (116989/1000000)⟩, ⟨689, true, (103873/1000000)⟩, ⟨167, true, (55257/500000)⟩, ⟨469, true, (82417/500000)⟩, ⟨467, true, (397/3125)⟩, ⟨456, true, (128809/1000000)⟩, ⟨269, false, (173929/250000)⟩, ⟨69, false, (725379/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [61, 0, 98, 99, 110, 92, 24], ⟨237, true, (75913/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [62, 1, 99, 100, 107, 90, 22], ⟨267, true, (1876/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [62, 73, 37, 101, 96, 72, 32], ⟨678, true, (48157/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 69, 96, 98, 103, 8, 75], ⟨457, true, (121437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [60, 15, 91, 3, 112, 107], ⟨57, true, (50611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [61, 16, 92, 4, 110, 33, 102], ⟨79, true, (12453/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [62, 17, 93, 5, 61, 51], ⟨378, false, (99443/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [63, 18, 94, 6, 95, 87], ⟨157, true, (67727/500000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (67727/500000)⟩, ⟨378, false, (99443/250000)⟩, ⟨79, true, (12453/100000)⟩, ⟨57, true, (50611/500000)⟩, ⟨457, true, (121437/1000000)⟩, ⟨678, true, (48157/500000)⟩, ⟨267, true, (1876/15625)⟩, ⟨237, true, (75913/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [64, 19, 95, 7, 22, 25, 77], ⟨179, true, (129649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [63, 84, 95, 8, 29, 21, 77], ⟨578, true, (13623/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [63, 6, 97, 25, 117, 37, 23], ⟨17, true, (124309/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [61, 1, 40, 98, 68, 59, 92], ⟨347, false, (65589/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [62, 2, 41, 99, 68, 24], ⟨357, false, (22919/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [19, 79, 99, 11, 35, 18, 85], ⟨457, true, (3841/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [20, 80, 100, 12, 34, 45, 82], ⟨578, true, (34079/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 86, 48, 97, 24, 105], ⟨127, true, (3471/25000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (3471/25000)⟩, ⟨578, true, (34079/250000)⟩, ⟨457, true, (3841/31250)⟩, ⟨357, false, (22919/50000)⟩, ⟨347, false, (65589/125000)⟩, ⟨17, true, (124309/1000000)⟩, ⟨578, true, (13623/100000)⟩, ⟨179, true, (129649/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (3471/25000)⟩, ⟨578, true, (34079/250000)⟩, ⟨457, true, (3841/31250)⟩, ⟨357, false, (22919/50000)⟩, ⟨347, false, (65589/125000)⟩, ⟨17, true, (124309/1000000)⟩, ⟨179, true, (129649/1000000)⟩, ⟨157, true, (67727/500000)⟩, ⟨378, false, (99443/250000)⟩, ⟨79, true, (12453/100000)⟩, ⟨57, true, (50611/500000)⟩, ⟨678, true, (48157/500000)⟩, ⟨689, true, (103873/1000000)⟩, ⟨167, true, (55257/500000)⟩, ⟨469, true, (82417/500000)⟩, ⟨467, true, (397/3125)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (1521/10000)⟩, ⟨15, true, (107133/1000000)⟩, ⟨247, true, (49501/500000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨147, false, (209263/500000)⟩, ⟨14, true, (298923/1000000)⟩, ⟨278, true, (214017/1000000)⟩, ⟨168, true, (119839/1000000)⟩, ⟨137, true, (178969/1000000)⟩, ⟨479, true, (7191/62500)⟩, ⟨37, true, (10143/62500)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (108559/1000000)⟩, ⟨359, true, (131637/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 24, 25, 27, 29, 31, 32, 35, 43, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 110, 112, 115, 117, 119, 120, 121, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [39, 61, 26, 70, 40, 16], ⟨457, false, (319583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 62, 27, 71, 32, 63, 60], ⟨579, true, (97099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [6, 17, 69, 73, 32, 25, 7], ⟨16, true, (14509/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 18, 70, 74, 75, 29], ⟨136, true, (6189/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [8, 19, 71, 75, 44, 3], ⟨456, false, (178501/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [9, 20, 72, 76, 44, 27], ⟨146, false, (319987/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 13, 32, 24, 75, 69, 27], ⟨478, true, (25743/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [15, 18, 73, 74, 35, 89], ⟨36, true, (51587/500000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (51587/500000)⟩, ⟨478, true, (25743/200000)⟩, ⟨146, false, (319987/500000)⟩, ⟨456, false, (178501/500000)⟩, ⟨136, true, (6189/40000)⟩, ⟨16, true, (14509/100000)⟩, ⟨579, true, (97099/1000000)⟩, ⟨457, false, (319583/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 21, 23, 69, 86, 25, 85], ⟨237, true, (162041/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [3, 22, 24, 70, 25, 4], ⟨457, false, (285229/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 68, 11, 17, 93, 40, 92], ⟨37, true, (184491/1000000)⟩⟩, ⟨.polynomial 46, [3, 90, 77], ⟨38, true, (144587/500000)⟩⟩, ⟨.polynomial 47, [1, 21, 76], ⟨39, true, (402021/1000000)⟩⟩, ⟨.polynomial 48, [94, 23, 15], ⟨45, true, (158567/500000)⟩⟩, ⟨.polynomial 49, [95, 19, 75], ⟨14, true, (310309/1000000)⟩⟩, ⟨.polynomial 50, [96, 24, 42], ⟨49, true, (166293/500000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (166293/500000)⟩, ⟨14, true, (310309/1000000)⟩, ⟨45, true, (158567/500000)⟩, ⟨39, true, (402021/1000000)⟩, ⟨38, true, (144587/500000)⟩, ⟨37, true, (184491/1000000)⟩, ⟨457, false, (285229/1000000)⟩, ⟨237, true, (162041/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 51, [7, 90, 34], ⟨235, true, (407141/1000000)⟩⟩, ⟨.polynomial 52, [37, 91, 19], ⟨245, true, (157457/500000)⟩⟩, ⟨.polynomial 53, [92, 42, 19], ⟨258, true, (443333/1000000)⟩⟩, ⟨.polynomial 54, [58, 90, 15], ⟨146, false, (62877/100000)⟩⟩, ⟨.polynomial 55, [91, 87, 35], ⟨347, true, (3913/12500)⟩⟩, ⟨.polynomial 56, [92, 86, 35], ⟨349, true, (175417/500000)⟩⟩, ⟨.polynomial 57, [18, 88, 47], ⟨138, true, (91891/250000)⟩⟩, ⟨.polynomial 0, [49, 87, 29], ⟨139, true, (200809/500000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (200809/500000)⟩, ⟨138, true, (91891/250000)⟩, ⟨349, true, (175417/500000)⟩, ⟨347, true, (3913/12500)⟩, ⟨146, false, (62877/100000)⟩, ⟨258, true, (443333/1000000)⟩, ⟨245, true, (157457/500000)⟩, ⟨235, true, (407141/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [91, 90, 35], ⟨378, true, (141157/500000)⟩⟩, ⟨.polynomial 59, [91, 90, 37], ⟨389, true, (289873/1000000)⟩⟩, ⟨.polynomial 60, [87, 19, 84], ⟨148, true, (62943/200000)⟩⟩, ⟨.polynomial 61, [34, 28, 85], ⟨158, true, (36477/100000)⟩⟩, ⟨.polynomial 62, [17, 94, 16, 95, 36], ⟨36, true, (110743/1000000)⟩⟩, ⟨.polynomial 63, [92, 58, 91, 2, 45], ⟨489, true, (16247/125000)⟩⟩, ⟨.polynomial 64, [16, 89, 49, 92, 46], ⟨59, true, (128943/1000000)⟩⟩, ⟨.polynomial 3, [13, 90, 106, 93, 47], ⟨259, true, (200149/1000000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (200149/1000000)⟩, ⟨59, true, (128943/1000000)⟩, ⟨489, true, (16247/125000)⟩, ⟨36, true, (110743/1000000)⟩, ⟨158, true, (36477/100000)⟩, ⟨148, true, (62943/200000)⟩, ⟨389, true, (289873/1000000)⟩, ⟨378, true, (141157/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [105, 91, 100, 94, 48], ⟨359, true, (200043/1000000)⟩⟩, ⟨.polynomial 65, [96, 92, 95, 5, 49], ⟨589, true, (69563/500000)⟩⟩, ⟨.polynomial 5, [120, 106, 19, 51, 78], ⟨13, true, (43103/250000)⟩⟩, ⟨.polynomial 66, [107, 114, 8, 6, 104, 32, 71], ⟨46, true, (32721/200000)⟩⟩, ⟨.polynomial 9, [120, 110, 15, 123, 117, 19, 81], ⟨37, true, (37897/200000)⟩⟩, ⟨.polynomial 11, [16, 5, 101, 19, 15, 111, 85], ⟨479, true, (165433/1000000)⟩⟩, ⟨.polynomial 12, [96, 21, 13, 113, 15, 112, 80], ⟨137, true, (204757/1000000)⟩⟩, ⟨.polynomial 13, [0, 7, 103, 114, 15, 113, 87], ⟨179, true, (146471/1000000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (146471/1000000)⟩, ⟨137, true, (204757/1000000)⟩, ⟨479, true, (165433/1000000)⟩, ⟨37, true, (37897/200000)⟩, ⟨46, true, (32721/200000)⟩, ⟨13, true, (43103/250000)⟩, ⟨589, true, (69563/500000)⟩, ⟨359, true, (200043/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨179, true, (146471/1000000)⟩, ⟨137, true, (204757/1000000)⟩, ⟨479, true, (165433/1000000)⟩, ⟨37, true, (37897/200000)⟩, ⟨46, true, (32721/200000)⟩, ⟨13, true, (43103/250000)⟩, ⟨589, true, (69563/500000)⟩, ⟨359, true, (200043/1000000)⟩, ⟨259, true, (200149/1000000)⟩, ⟨59, true, (128943/1000000)⟩, ⟨489, true, (16247/125000)⟩, ⟨36, true, (110743/1000000)⟩, ⟨148, true, (62943/200000)⟩, ⟨389, true, (289873/1000000)⟩, ⟨378, true, (141157/500000)⟩, ⟨139, true, (200809/500000)⟩, ⟨349, true, (175417/500000)⟩, ⟨347, true, (3913/12500)⟩, ⟨146, false, (62877/100000)⟩, ⟨258, true, (443333/1000000)⟩, ⟨235, true, (407141/1000000)⟩, ⟨49, true, (166293/500000)⟩, ⟨14, true, (310309/1000000)⟩, ⟨45, true, (158567/500000)⟩, ⟨39, true, (402021/1000000)⟩, ⟨457, false, (285229/1000000)⟩, ⟨237, true, (162041/1000000)⟩, ⟨136, true, (6189/40000)⟩, ⟨579, true, (97099/1000000)⟩, ⟨127, true, (3471/25000)⟩, ⟨457, true, (3841/31250)⟩, ⟨357, false, (22919/50000)⟩, ⟨17, true, (124309/1000000)⟩, ⟨79, true, (12453/100000)⟩, ⟨57, true, (50611/500000)⟩, ⟨167, true, (55257/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨278, true, (214017/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 36, 38, 40, 42, 43, 45, 49, 50, 53, 56, 57, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [14, 8, 13, 79, 71, 19, 55], ⟨789, true, (165597/1000000)⟩⟩, ⟨.polynomial 67, [80, 16, 29, 38, 9, 2, 46], ⟨279, true, (60139/500000)⟩⟩, ⟨.polynomial 68, [81, 15, 40, 9, 21, 73, 55], ⟨578, true, (147413/1000000)⟩⟩, ⟨.polynomial 17, [71, 16, 68, 19, 15, 74, 45], ⟨478, true, (64387/500000)⟩⟩, ⟨.polynomial 19, [97, 34, 24, 90, 95, 21, 66], ⟨247, true, (118501/1000000)⟩⟩, ⟨.polynomial 23, [83, 89, 27, 78, 10, 72, 68], ⟨168, true, (130383/1000000)⟩⟩, ⟨.polynomial 69, [22, 90, 27, 79, 30, 73, 69], ⟨689, true, (120269/1000000)⟩⟩, ⟨.polynomial 24, [95, 72, 29, 21, 12, 3, 53], ⟨78, true, (80857/500000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (80857/500000)⟩, ⟨689, true, (120269/1000000)⟩, ⟨168, true, (130383/1000000)⟩, ⟨247, true, (118501/1000000)⟩, ⟨478, true, (64387/500000)⟩, ⟨578, true, (147413/1000000)⟩, ⟨279, true, (60139/500000)⟩, ⟨789, true, (165597/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [91, 73, 89, 22, 45, 4, 54], ⟨278, true, (242909/1000000)⟩⟩, ⟨.polynomial 70, [20, 93, 82], ⟨38, true, (296743/1000000)⟩⟩, ⟨.polynomial 28, [96, 43, 12], ⟨49, true, (382963/1000000)⟩⟩, ⟨.polynomial 29, [3, 44, 10], ⟨89, true, (451841/1000000)⟩⟩, ⟨.polynomial 71, [38, 10, 83], ⟨239, true, (375319/1000000)⟩⟩, ⟨.polynomial 31, [8, 92, 43], ⟨245, true, (334413/1000000)⟩⟩, ⟨.polynomial 33, [93, 5, 11], ⟨258, true, (241661/500000)⟩⟩, ⟨.polynomial 34, [61, 32, 16], ⟨147, false, (179349/500000)⟩⟩]
def state15 : List Endpoint := [⟨147, false, (179349/500000)⟩, ⟨258, true, (241661/500000)⟩, ⟨245, true, (334413/1000000)⟩, ⟨239, true, (375319/1000000)⟩, ⟨89, true, (451841/1000000)⟩, ⟨49, true, (382963/1000000)⟩, ⟨38, true, (296743/1000000)⟩, ⟨278, true, (242909/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [17, 87, 16], ⟨139, true, (111057/250000)⟩⟩, ⟨.polynomial 72, [90, 89, 10], ⟨389, true, (306269/1000000)⟩⟩, ⟨.polynomial 37, [86, 14, 83], ⟨148, true, (157387/500000)⟩⟩, ⟨.polynomial 73, [54, 19, 83], ⟨169, true, (69997/200000)⟩⟩, ⟨.polynomial 40, [42, 80], ⟨15, true, (55607/500000)⟩⟩, ⟨.polynomial 41, [35, 52], ⟨358, true, (19477/125000)⟩⟩, ⟨.polynomial 42, [39, 69], ⟨357, true, (85329/500000)⟩⟩, ⟨.polynomial 74, [3, 41], ⟨149, true, (16859/125000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (16859/125000)⟩, ⟨357, true, (85329/500000)⟩, ⟨358, true, (19477/125000)⟩, ⟨15, true, (55607/500000)⟩, ⟨169, true, (69997/200000)⟩, ⟨148, true, (157387/500000)⟩, ⟨389, true, (306269/1000000)⟩, ⟨139, true, (111057/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [85, 97, 108, 35, 46, 102, 5], ⟨146, true, (374649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [86, 98, 109, 36, 111, 42, 21], ⟨467, true, (136439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [87, 99, 110, 37, 15, 42, 36], ⟨469, true, (52087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [88, 100, 111, 38, 59, 28, 92], ⟨167, true, (58331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [89, 101, 112, 39, 16, 10], ⟨689, true, (31347/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [89, 59, 63, 115, 122, 112, 49], ⟨237, true, (33239/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [89, 98, 62, 116, 114, 97, 24], ⟨678, true, (97617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [88, 30, 64, 23, 54, 101, 100], ⟨457, true, (27069/200000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (27069/200000)⟩, ⟨678, true, (97617/1000000)⟩, ⟨237, true, (33239/200000)⟩, ⟨689, true, (31347/250000)⟩, ⟨167, true, (58331/500000)⟩, ⟨469, true, (52087/250000)⟩, ⟨467, true, (136439/1000000)⟩, ⟨146, true, (374649/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [87, 9, 111, 2, 123, 119], ⟨57, true, (52759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [88, 10, 112, 3, 87, 77], ⟨378, false, (198259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [89, 11, 113, 4, 114, 109], ⟨157, true, (143923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [88, 106, 33, 5, 20, 13, 41], ⟨578, true, (92151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [88, 4, 115, 31, 126, 58, 15], ⟨17, true, (127079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [88, 105, 66, 32, 45, 106, 103], ⟨579, true, (6523/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [87, 2, 29, 117, 127, 47, 26], ⟨79, true, (17999/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [88, 3, 30, 118, 95, 86, 115], ⟨347, false, (517899/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, false, (517899/1000000)⟩, ⟨79, true, (17999/125000)⟩, ⟨579, true, (6523/62500)⟩, ⟨17, true, (127079/1000000)⟩, ⟨578, true, (92151/500000)⟩, ⟨157, true, (143923/1000000)⟩, ⟨378, false, (198259/500000)⟩, ⟨57, true, (52759/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, false, (517899/1000000)⟩, ⟨79, true, (17999/125000)⟩, ⟨579, true, (6523/62500)⟩, ⟨17, true, (127079/1000000)⟩, ⟨578, true, (92151/500000)⟩, ⟨157, true, (143923/1000000)⟩, ⟨378, false, (198259/500000)⟩, ⟨57, true, (52759/500000)⟩, ⟨678, true, (97617/1000000)⟩, ⟨689, true, (31347/250000)⟩, ⟨167, true, (58331/500000)⟩, ⟨469, true, (52087/250000)⟩, ⟨467, true, (136439/1000000)⟩, ⟨146, true, (374649/1000000)⟩, ⟨149, true, (16859/125000)⟩, ⟨357, true, (85329/500000)⟩, ⟨358, true, (19477/125000)⟩, ⟨15, true, (55607/500000)⟩, ⟨148, true, (157387/500000)⟩, ⟨139, true, (111057/250000)⟩, ⟨147, false, (179349/500000)⟩, ⟨245, true, (334413/1000000)⟩, ⟨239, true, (375319/1000000)⟩, ⟨38, true, (296743/1000000)⟩, ⟨278, true, (242909/1000000)⟩, ⟨168, true, (130383/1000000)⟩, ⟨247, true, (118501/1000000)⟩, ⟨279, true, (60139/500000)⟩, ⟨789, true, (165597/1000000)⟩, ⟨179, true, (146471/1000000)⟩, ⟨137, true, (204757/1000000)⟩, ⟨479, true, (165433/1000000)⟩, ⟨37, true, (37897/200000)⟩, ⟨46, true, (32721/200000)⟩, ⟨13, true, (43103/250000)⟩, ⟨359, true, (200043/1000000)⟩, ⟨489, true, (16247/125000)⟩, ⟨347, true, (3913/12500)⟩, ⟨14, true, (310309/1000000)⟩, ⟨457, false, (285229/1000000)⟩, ⟨136, true, (6189/40000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 30, 31, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 47, 50, 57, 62, 65, 67, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [53, 4, 24, 82, 59, 16], ⟨357, false, (4291/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 29, 28, 25, 22, 74, 73], ⟨457, true, (13861/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [52, 15, 42, 82, 48, 47], ⟨169, false, (36067/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 74, 33, 40, 98, 97, 95], ⟨27, true, (55999/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [54, 75, 34, 41, 46, 88], ⟨127, true, (7729/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [5, 17, 82, 85, 39, 43, 8], ⟨16, true, (42981/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 18, 83, 86, 87, 36], ⟨136, true, (161391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [7, 19, 84, 87, 58, 46], ⟨456, false, (10919/31250)⟩⟩]
def state19 : List Endpoint := [⟨456, false, (10919/31250)⟩, ⟨136, true, (161391/1000000)⟩, ⟨16, true, (42981/250000)⟩, ⟨127, true, (7729/50000)⟩, ⟨27, true, (55999/500000)⟩, ⟨169, false, (36067/62500)⟩, ⟨457, true, (13861/100000)⟩, ⟨357, false, (4291/10000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [8, 20, 85, 88, 58, 28], ⟨146, false, (15653/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [15, 17, 85, 86, 41, 32], ⟨36, true, (2851/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [1, 20, 22, 81, 51, 2], ⟨457, false, (137423/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [55, 79, 15, 16, 101, 45, 34], ⟨37, true, (117431/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [9, 79, 41, 22, 54, 97, 34], ⟨237, true, (180049/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [10, 80, 42, 23, 31, 83, 49], ⟨478, true, (27243/200000)⟩⟩, ⟨.polynomial 75, [4, 47, 94], ⟨34, true, (74129/200000)⟩⟩, ⟨.polynomial 46, [5, 102, 91], ⟨38, true, (7501/25000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (7501/25000)⟩, ⟨34, true, (74129/200000)⟩, ⟨478, true, (27243/200000)⟩, ⟨237, true, (180049/1000000)⟩, ⟨37, true, (117431/500000)⟩, ⟨457, false, (137423/500000)⟩, ⟨36, true, (2851/25000)⟩, ⟨146, false, (15653/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [4, 17, 90], ⟨39, true, (235927/500000)⟩⟩, ⟨.polynomial 48, [106, 24, 15], ⟨45, true, (42141/125000)⟩⟩, ⟨.polynomial 49, [107, 21, 89], ⟨14, true, (313079/1000000)⟩⟩, ⟨.polynomial 50, [108, 20, 50], ⟨49, true, (16097/40000)⟩⟩, ⟨.polynomial 51, [7, 102, 35], ⟨235, true, (443707/1000000)⟩⟩, ⟨.polynomial 52, [47, 103, 19], ⟨245, true, (350111/1000000)⟩⟩, ⟨.polynomial 53, [104, 46, 26], ⟨258, true, (520211/1000000)⟩⟩, ⟨.polynomial 54, [73, 103, 16], ⟨146, false, (77763/125000)⟩⟩]
def state21 : List Endpoint := [⟨146, false, (77763/125000)⟩, ⟨258, true, (520211/1000000)⟩, ⟨245, true, (350111/1000000)⟩, ⟨235, true, (443707/1000000)⟩, ⟨49, true, (16097/40000)⟩, ⟨14, true, (313079/1000000)⟩, ⟨45, true, (42141/125000)⟩, ⟨39, true, (235927/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [104, 101, 36], ⟨347, true, (322439/1000000)⟩⟩, ⟨.polynomial 56, [105, 100, 36], ⟨349, true, (98587/250000)⟩⟩, ⟨.polynomial 57, [19, 102, 51], ⟨138, true, (192387/500000)⟩⟩, ⟨.polynomial 58, [104, 103, 35], ⟨378, true, (283617/1000000)⟩⟩, ⟨.polynomial 59, [104, 103, 37], ⟨389, true, (77847/250000)⟩⟩, ⟨.polynomial 60, [100, 15, 97], ⟨148, true, (64443/200000)⟩⟩, ⟨.polynomial 61, [35, 34, 98], ⟨158, true, (16849/40000)⟩⟩, ⟨.polynomial 62, [19, 107, 15, 108, 37], ⟨36, true, (7841/62500)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (7841/62500)⟩, ⟨158, true, (16849/40000)⟩, ⟨148, true, (64443/200000)⟩, ⟨389, true, (77847/250000)⟩, ⟨378, true, (283617/1000000)⟩, ⟨138, true, (192387/500000)⟩, ⟨349, true, (98587/250000)⟩, ⟨347, true, (322439/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨36, true, (7841/62500)⟩, ⟨158, true, (16849/40000)⟩, ⟨148, true, (64443/200000)⟩, ⟨389, true, (77847/250000)⟩, ⟨378, true, (283617/1000000)⟩, ⟨138, true, (192387/500000)⟩, ⟨349, true, (98587/250000)⟩, ⟨347, true, (322439/1000000)⟩, ⟨146, false, (77763/125000)⟩, ⟨258, true, (520211/1000000)⟩, ⟨245, true, (350111/1000000)⟩, ⟨235, true, (443707/1000000)⟩, ⟨49, true, (16097/40000)⟩, ⟨14, true, (313079/1000000)⟩, ⟨45, true, (42141/125000)⟩, ⟨39, true, (235927/500000)⟩, ⟨34, true, (74129/200000)⟩, ⟨37, true, (117431/500000)⟩, ⟨457, false, (137423/500000)⟩, ⟨136, true, (161391/1000000)⟩, ⟨16, true, (42981/250000)⟩, ⟨127, true, (7729/50000)⟩, ⟨27, true, (55999/500000)⟩, ⟨457, true, (13861/100000)⟩, ⟨357, false, (4291/10000)⟩, ⟨579, true, (6523/62500)⟩, ⟨17, true, (127079/1000000)⟩, ⟨578, true, (92151/500000)⟩, ⟨167, true, (58331/500000)⟩, ⟨149, true, (16859/125000)⟩, ⟨357, true, (85329/500000)⟩, ⟨15, true, (55607/500000)⟩, ⟨139, true, (111057/250000)⟩, ⟨247, true, (118501/1000000)⟩, ⟨359, true, (200043/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 25, 26, 27, 28, 30, 31, 34, 35, 36, 42, 46, 47, 49, 51, 58, 67, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [66, 29, 65, 2, 35], ⟨489, true, (69459/500000)⟩⟩, ⟨.polynomial 64, [15, 63, 32, 66, 36], ⟨59, true, (6813/50000)⟩⟩, ⟨.polynomial 3, [12, 64, 78, 67, 37], ⟨259, true, (105423/500000)⟩⟩, ⟨.polynomial 65, [69, 65, 68, 4, 38], ⟨589, true, (39071/250000)⟩⟩, ⟨.polynomial 5, [88, 78, 17, 40, 52], ⟨13, true, (173293/1000000)⟩⟩, ⟨.polynomial 76, [38, 35, 80, 12, 23], ⟨237, true, (45671/250000)⟩⟩, ⟨.polynomial 66, [80, 86, 8, 6, 78, 26, 46], ⟨46, true, (2739/15625)⟩⟩, ⟨.polynomial 77, [24, 4, 74, 92, 22, 82, 59], ⟨79, true, (36393/250000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (36393/250000)⟩, ⟨46, true, (2739/15625)⟩, ⟨237, true, (45671/250000)⟩, ⟨13, true, (173293/1000000)⟩, ⟨589, true, (39071/250000)⟩, ⟨259, true, (105423/500000)⟩, ⟨59, true, (6813/50000)⟩, ⟨489, true, (69459/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [15, 5, 75, 18, 14, 83, 60], ⟨479, true, (182233/1000000)⟩⟩, ⟨.polynomial 12, [70, 20, 13, 85, 14, 84, 55], ⟨137, true, (52839/250000)⟩⟩, ⟨.polynomial 13, [0, 7, 77, 86, 42, 85, 62], ⟨179, true, (15649/100000)⟩⟩, ⟨.polynomial 14, [15, 8, 14, 86, 78, 20, 63], ⟨789, true, (1457/8000)⟩⟩, ⟨.polynomial 67, [87, 44, 37, 48, 9, 2, 54], ⟨279, true, (131199/1000000)⟩⟩, ⟨.polynomial 78, [98, 80, 88, 28, 35, 47, 63], ⟨57, true, (54781/500000)⟩⟩, ⟨.polynomial 17, [78, 17, 75, 20, 16, 81, 53], ⟨478, true, (138549/1000000)⟩⟩, ⟨.polynomial 19, [102, 38, 26, 97, 100, 22, 73], ⟨247, true, (31479/250000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (31479/250000)⟩, ⟨478, true, (138549/1000000)⟩, ⟨57, true, (54781/500000)⟩, ⟨279, true, (131199/1000000)⟩, ⟨789, true, (1457/8000)⟩, ⟨179, true, (15649/100000)⟩, ⟨137, true, (52839/250000)⟩, ⟨479, true, (182233/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [90, 96, 29, 85, 11, 79, 75], ⟨168, true, (32697/250000)⟩⟩, ⟨.polynomial 69, [23, 97, 29, 86, 32, 80, 76], ⟨689, true, (140567/1000000)⟩⟩, ⟨.polynomial 24, [34, 79, 31, 22, 13, 3, 61], ⟨78, true, (84013/500000)⟩⟩, ⟨.polynomial 25, [98, 80, 96, 23, 55, 4, 62], ⟨278, true, (7713/31250)⟩⟩, ⟨.polynomial 70, [20, 100, 89], ⟨38, true, (9733/31250)⟩⟩, ⟨.polynomial 26, [38, 13, 88], ⟨39, true, (236717/500000)⟩⟩, ⟨.polynomial 79, [104, 8, 45], ⟨45, true, (85293/250000)⟩⟩, ⟨.polynomial 28, [105, 15, 14], ⟨49, true, (84161/200000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (84161/200000)⟩, ⟨45, true, (85293/250000)⟩, ⟨39, true, (236717/500000)⟩, ⟨38, true, (9733/31250)⟩, ⟨278, true, (7713/31250)⟩, ⟨78, true, (84013/500000)⟩, ⟨689, true, (140567/1000000)⟩, ⟨168, true, (32697/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [5, 16, 12], ⟨89, true, (495723/1000000)⟩⟩, ⟨.polynomial 71, [19, 12, 92], ⟨239, true, (406883/1000000)⟩⟩, ⟨.polynomial 31, [10, 101, 49], ⟨245, true, (178763/500000)⟩⟩, ⟨.polynomial 33, [102, 7, 54], ⟨258, true, (262059/500000)⟩⟩, ⟨.polynomial 36, [18, 95, 17], ⟨139, true, (230423/500000)⟩⟩, ⟨.polynomial 72, [98, 97, 11], ⟨389, true, (326567/1000000)⟩⟩, ⟨.polynomial 37, [94, 15, 91], ⟨148, true, (324549/1000000)⟩⟩, ⟨.polynomial 73, [59, 20, 91], ⟨169, true, (45769/125000)⟩⟩]
def state26 : List Endpoint := [⟨169, true, (45769/125000)⟩, ⟨148, true, (324549/1000000)⟩, ⟨389, true, (326567/1000000)⟩, ⟨139, true, (230423/500000)⟩, ⟨258, true, (262059/500000)⟩, ⟨245, true, (178763/500000)⟩, ⟨239, true, (406883/1000000)⟩, ⟨89, true, (495723/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [93, 21, 20], ⟨189, true, (86323/200000)⟩⟩, ⟨.polynomial 40, [46, 89], ⟨15, true, (112207/1000000)⟩⟩, ⟨.polynomial 41, [38, 58], ⟨358, true, (164653/1000000)⟩⟩, ⟨.polynomial 42, [42, 79], ⟨357, true, (87891/500000)⟩⟩, ⟨.polynomial 74, [4, 44], ⟨149, true, (2242/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [94, 106, 117, 37, 50, 111, 6], ⟨146, true, (378641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [95, 107, 118, 38, 120, 45, 23], ⟨467, true, (141111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [96, 108, 119, 39, 15, 45, 38], ⟨469, true, (56947/250000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (56947/250000)⟩, ⟨467, true, (141111/1000000)⟩, ⟨146, true, (378641/1000000)⟩, ⟨149, true, (2242/15625)⟩, ⟨357, true, (87891/500000)⟩, ⟨358, true, (164653/1000000)⟩, ⟨15, true, (112207/1000000)⟩, ⟨189, true, (86323/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [97, 109, 120, 40, 66, 30, 101], ⟨167, true, (29553/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [96, 32, 33, 123, 121, 104, 23], ⟨678, true, (98357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [96, 30, 34, 23, 19, 108, 107], ⟨457, true, (144567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [95, 7, 118, 37, 94, 84], ⟨378, false, (99043/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [96, 8, 119, 38, 120, 115], ⟨157, true, (146261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [95, 112, 32, 39, 17, 10, 41], ⟨578, true, (50793/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [95, 3, 121, 30, 130, 59, 12], ⟨17, true, (127867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [95, 111, 68, 31, 44, 112, 109], ⟨579, true, (105503/1000000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (105503/1000000)⟩, ⟨17, true, (127867/1000000)⟩, ⟨578, true, (50793/250000)⟩, ⟨157, true, (146261/1000000)⟩, ⟨378, false, (99043/250000)⟩, ⟨457, true, (144567/1000000)⟩, ⟨678, true, (98357/1000000)⟩, ⟨167, true, (29553/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨579, true, (105503/1000000)⟩, ⟨17, true, (127867/1000000)⟩, ⟨578, true, (50793/250000)⟩, ⟨157, true, (146261/1000000)⟩, ⟨378, false, (99043/250000)⟩, ⟨678, true, (98357/1000000)⟩, ⟨167, true, (29553/250000)⟩, ⟨469, true, (56947/250000)⟩, ⟨467, true, (141111/1000000)⟩, ⟨146, true, (378641/1000000)⟩, ⟨149, true, (2242/15625)⟩, ⟨357, true, (87891/500000)⟩, ⟨358, true, (164653/1000000)⟩, ⟨15, true, (112207/1000000)⟩, ⟨189, true, (86323/200000)⟩, ⟨148, true, (324549/1000000)⟩, ⟨389, true, (326567/1000000)⟩, ⟨139, true, (230423/500000)⟩, ⟨245, true, (178763/500000)⟩, ⟨239, true, (406883/1000000)⟩, ⟨89, true, (495723/1000000)⟩, ⟨39, true, (236717/500000)⟩, ⟨38, true, (9733/31250)⟩, ⟨278, true, (7713/31250)⟩, ⟨168, true, (32697/250000)⟩, ⟨247, true, (31479/250000)⟩, ⟨57, true, (54781/500000)⟩, ⟨279, true, (131199/1000000)⟩, ⟨789, true, (1457/8000)⟩, ⟨179, true, (15649/100000)⟩, ⟨137, true, (52839/250000)⟩, ⟨479, true, (182233/1000000)⟩, ⟨46, true, (2739/15625)⟩, ⟨13, true, (173293/1000000)⟩, ⟨59, true, (6813/50000)⟩, ⟨489, true, (69459/500000)⟩, ⟨347, true, (322439/1000000)⟩, ⟨146, false, (77763/125000)⟩, ⟨14, true, (313079/1000000)⟩, ⟨37, true, (117431/500000)⟩, ⟨457, false, (137423/500000)⟩, ⟨136, true, (161391/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 26, 27, 28, 31, 32, 34, 35, 36, 37, 38, 39, 41, 43, 46, 47, 55, 56, 61, 65, 66, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [53, 2, 23, 82, 90, 34, 20], ⟨79, true, (37823/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [54, 3, 24, 83, 61, 52, 80], ⟨347, false, (258489/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [55, 4, 25, 84, 61, 14], ⟨357, false, (212271/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 31, 30, 26, 21, 76, 75], ⟨457, true, (29593/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [54, 13, 45, 84, 50, 49], ⟨169, false, (575361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [55, 76, 35, 41, 99, 98, 96], ⟨27, true, (11261/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [56, 77, 36, 42, 49, 90], ⟨127, true, (9913/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [5, 15, 84, 87, 40, 45, 8], ⟨16, true, (10849/62500)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (10849/62500)⟩, ⟨127, true, (9913/62500)⟩, ⟨27, true, (11261/100000)⟩, ⟨169, false, (575361/1000000)⟩, ⟨457, true, (29593/200000)⟩, ⟨357, false, (212271/500000)⟩, ⟨347, false, (258489/500000)⟩, ⟨79, true, (37823/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 16, 85, 88, 89, 38], ⟨136, true, (32573/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [7, 17, 86, 89, 60, 49], ⟨456, false, (173667/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [14, 15, 86, 87, 49, 32], ⟨36, true, (64123/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [48, 17, 19, 82, 53, 1], ⟨457, false, (135979/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 79, 41, 18, 55, 97, 31], ⟨237, true, (93777/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [8, 80, 42, 19, 28, 83, 48], ⟨478, true, (139861/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [58, 42, 43, 82, 47, 36, 35], ⟨37, true, (245081/1000000)⟩⟩, ⟨.polynomial 75, [4, 47, 95], ⟨34, true, (198271/500000)⟩⟩]
def state30 : List Endpoint := [⟨34, true, (198271/500000)⟩, ⟨37, true, (245081/1000000)⟩, ⟨478, true, (139861/1000000)⟩, ⟨237, true, (93777/500000)⟩, ⟨457, false, (135979/500000)⟩, ⟨36, true, (64123/500000)⟩, ⟨456, false, (173667/500000)⟩, ⟨136, true, (32573/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [5, 103, 92], ⟨38, true, (157123/500000)⟩⟩, ⟨.polynomial 47, [2, 16, 91], ⟨39, true, (489373/1000000)⟩⟩, ⟨.polynomial 48, [107, 44, 14], ⟨45, true, (350527/1000000)⟩⟩, ⟨.polynomial 49, [108, 20, 90], ⟨14, true, (313867/1000000)⟩⟩, ⟨.polynomial 50, [109, 19, 51], ⟨49, true, (17061/40000)⟩⟩, ⟨.polynomial 51, [8, 103, 32], ⟨235, true, (28521/62500)⟩⟩, ⟨.polynomial 52, [47, 104, 18], ⟨245, true, (366881/1000000)⟩⟩, ⟨.polynomial 53, [105, 46, 25], ⟨258, true, (135747/250000)⟩⟩]
def state31 : List Endpoint := [⟨258, true, (135747/250000)⟩, ⟨245, true, (366881/1000000)⟩, ⟨235, true, (28521/62500)⟩, ⟨49, true, (17061/40000)⟩, ⟨14, true, (313867/1000000)⟩, ⟨45, true, (350527/1000000)⟩, ⟨39, true, (489373/1000000)⟩, ⟨38, true, (157123/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨258, true, (135747/250000)⟩, ⟨245, true, (366881/1000000)⟩, ⟨235, true, (28521/62500)⟩, ⟨49, true, (17061/40000)⟩, ⟨14, true, (313867/1000000)⟩, ⟨45, true, (350527/1000000)⟩, ⟨39, true, (489373/1000000)⟩, ⟨38, true, (157123/500000)⟩, ⟨34, true, (198271/500000)⟩, ⟨37, true, (245081/1000000)⟩, ⟨478, true, (139861/1000000)⟩, ⟨457, false, (135979/500000)⟩, ⟨136, true, (32573/200000)⟩, ⟨16, true, (10849/62500)⟩, ⟨127, true, (9913/62500)⟩, ⟨27, true, (11261/100000)⟩, ⟨457, true, (29593/200000)⟩, ⟨357, false, (212271/500000)⟩, ⟨579, true, (105503/1000000)⟩, ⟨17, true, (127867/1000000)⟩, ⟨578, true, (50793/250000)⟩, ⟨157, true, (146261/1000000)⟩, ⟨378, false, (99043/250000)⟩, ⟨678, true, (98357/1000000)⟩, ⟨167, true, (29553/250000)⟩, ⟨469, true, (56947/250000)⟩, ⟨467, true, (141111/1000000)⟩, ⟨149, true, (2242/15625)⟩, ⟨357, true, (87891/500000)⟩, ⟨358, true, (164653/1000000)⟩, ⟨15, true, (112207/1000000)⟩, ⟨189, true, (86323/200000)⟩, ⟨389, true, (326567/1000000)⟩, ⟨139, true, (230423/500000)⟩, ⟨168, true, (32697/250000)⟩, ⟨247, true, (31479/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 48, 49, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [43, 73, 12], ⟨146, false, (62063/100000)⟩⟩, ⟨.polynomial 55, [74, 71, 27], ⟨347, true, (327111/1000000)⟩⟩, ⟨.polynomial 56, [75, 70, 27], ⟨349, true, (103447/250000)⟩⟩, ⟨.polynomial 57, [15, 72, 37], ⟨138, true, (386653/1000000)⟩⟩, ⟨.polynomial 58, [74, 73, 27], ⟨378, true, (284357/1000000)⟩⟩, ⟨.polynomial 60, [69, 15, 66], ⟨148, true, (325861/1000000)⟩⟩, ⟨.polynomial 61, [27, 26, 67], ⟨158, true, (442433/1000000)⟩⟩, ⟨.polynomial 62, [16, 76, 14, 77, 29], ⟨36, true, (1313/10000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (1313/10000)⟩, ⟨158, true, (442433/1000000)⟩, ⟨148, true, (325861/1000000)⟩, ⟨378, true, (284357/1000000)⟩, ⟨138, true, (386653/1000000)⟩, ⟨349, true, (103447/250000)⟩, ⟨347, true, (327111/1000000)⟩, ⟨146, false, (62063/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [74, 35, 73, 2, 44], ⟨489, true, (28529/200000)⟩⟩, ⟨.polynomial 64, [14, 71, 39, 74, 45], ⟨59, true, (70317/500000)⟩⟩, ⟨.polynomial 81, [12, 76, 11, 39, 56], ⟨345, true, (124561/1000000)⟩⟩, ⟨.polynomial 3, [12, 73, 87, 76, 47], ⟨259, true, (215943/1000000)⟩⟩, ⟨.polynomial 4, [1, 74, 83, 77, 48], ⟨359, true, (50091/250000)⟩⟩, ⟨.polynomial 65, [79, 75, 78, 6, 49], ⟨589, true, (162729/1000000)⟩⟩, ⟨.polynomial 5, [98, 88, 18, 51, 62], ⟨13, true, (21693/125000)⟩⟩, ⟨.polynomial 76, [50, 43, 90, 13, 26], ⟨237, true, (193247/1000000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (193247/1000000)⟩, ⟨13, true, (21693/125000)⟩, ⟨589, true, (162729/1000000)⟩, ⟨359, true, (50091/250000)⟩, ⟨259, true, (215943/1000000)⟩, ⟨345, true, (124561/1000000)⟩, ⟨59, true, (70317/500000)⟩, ⟨489, true, (28529/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 66, [90, 96, 10, 8, 88, 29, 56], ⟨46, true, (178943/1000000)⟩⟩, ⟨.polynomial 77, [26, 5, 84, 102, 23, 92, 69], ⟨79, true, (2379/15625)⟩⟩, ⟨.polynomial 11, [16, 6, 85, 19, 15, 93, 70], ⟨479, true, (47557/250000)⟩⟩, ⟨.polynomial 12, [80, 21, 14, 95, 15, 94, 65], ⟨137, true, (106649/500000)⟩⟩, ⟨.polynomial 13, [0, 8, 87, 96, 53, 95, 72], ⟨179, true, (16053/100000)⟩⟩, ⟨.polynomial 14, [16, 9, 53, 96, 88, 21, 73], ⟨789, true, (37789/200000)⟩⟩, ⟨.polynomial 67, [97, 55, 40, 59, 10, 2, 64], ⟨279, true, (135031/1000000)⟩⟩, ⟨.polynomial 78, [108, 90, 98, 29, 38, 10, 73], ⟨57, true, (1749/15625)⟩⟩]
def state34 : List Endpoint := [⟨57, true, (1749/15625)⟩, ⟨279, true, (135031/1000000)⟩, ⟨789, true, (37789/200000)⟩, ⟨179, true, (16053/100000)⟩, ⟨137, true, (106649/500000)⟩, ⟨479, true, (47557/250000)⟩, ⟨79, true, (2379/15625)⟩, ⟨46, true, (178943/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 17, [88, 56, 85, 21, 18, 91, 63], ⟨478, true, (143707/1000000)⟩⟩, ⟨.polynomial 19, [111, 41, 27, 107, 110, 23, 83], ⟨247, true, (64589/500000)⟩⟩, ⟨.polynomial 23, [100, 106, 30, 95, 11, 89, 85], ⟨168, true, (130903/1000000)⟩⟩, ⟨.polynomial 69, [24, 107, 30, 96, 33, 90, 86], ⟨689, true, (36833/250000)⟩⟩, ⟨.polynomial 24, [36, 89, 32, 23, 13, 3, 71], ⟨78, true, (34471/200000)⟩⟩, ⟨.polynomial 25, [108, 90, 106, 24, 66, 4, 72], ⟨278, true, (24891/100000)⟩⟩, ⟨.polynomial 82, [106, 8, 44, 16, 105, 61, 75], ⟨157, true, (149321/1000000)⟩⟩, ⟨.polynomial 70, [23, 111, 100], ⟨38, true, (3173/10000)⟩⟩]
def state35 : List Endpoint := [⟨38, true, (3173/10000)⟩, ⟨157, true, (149321/1000000)⟩, ⟨278, true, (24891/100000)⟩, ⟨78, true, (34471/200000)⟩, ⟨689, true, (36833/250000)⟩, ⟨168, true, (130903/1000000)⟩, ⟨247, true, (64589/500000)⟩, ⟨478, true, (143707/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨38, true, (3173/10000)⟩, ⟨157, true, (149321/1000000)⟩, ⟨278, true, (24891/100000)⟩, ⟨78, true, (34471/200000)⟩, ⟨689, true, (36833/250000)⟩, ⟨168, true, (130903/1000000)⟩, ⟨247, true, (64589/500000)⟩, ⟨478, true, (143707/1000000)⟩, ⟨57, true, (1749/15625)⟩, ⟨279, true, (135031/1000000)⟩, ⟨789, true, (37789/200000)⟩, ⟨179, true, (16053/100000)⟩, ⟨137, true, (106649/500000)⟩, ⟨479, true, (47557/250000)⟩, ⟨79, true, (2379/15625)⟩, ⟨46, true, (178943/1000000)⟩, ⟨237, true, (193247/1000000)⟩, ⟨13, true, (21693/125000)⟩, ⟨589, true, (162729/1000000)⟩, ⟨259, true, (215943/1000000)⟩, ⟨345, true, (124561/1000000)⟩, ⟨59, true, (70317/500000)⟩, ⟨489, true, (28529/200000)⟩, ⟨36, true, (1313/10000)⟩, ⟨378, true, (284357/1000000)⟩, ⟨349, true, (103447/250000)⟩, ⟨347, true, (327111/1000000)⟩, ⟨146, false, (62063/100000)⟩, ⟨14, true, (313867/1000000)⟩, ⟨37, true, (245081/1000000)⟩, ⟨457, false, (135979/500000)⟩, ⟨127, true, (9913/62500)⟩, ⟨457, true, (29593/200000)⟩, ⟨357, false, (212271/500000)⟩, ⟨17, true, (127867/1000000)⟩, ⟨578, true, (50793/250000)⟩, ⟨167, true, (29553/250000)⟩, ⟨357, true, (87891/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 29, 30, 31, 36, 41, 43, 46, 48, 49, 51, 52, 56, 60, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [29, 14, 68], ⟨39, true, (490337/1000000)⟩⟩, ⟨.polynomial 79, [83, 9, 33], ⟨45, true, (352901/1000000)⟩⟩, ⟨.polynomial 28, [84, 16, 15], ⟨49, true, (108871/250000)⟩⟩, ⟨.polynomial 29, [6, 17, 13], ⟨89, true, (128389/250000)⟩⟩, ⟨.polynomial 31, [10, 79, 36], ⟨245, true, (370143/1000000)⟩⟩, ⟨.polynomial 33, [80, 7, 40], ⟨258, true, (272541/500000)⟩⟩, ⟨.polynomial 83, [43, 18, 7], ⟨135, true, (538401/1000000)⟩⟩, ⟨.polynomial 36, [19, 75, 18], ⟨139, true, (116707/250000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (116707/250000)⟩, ⟨135, true, (538401/1000000)⟩, ⟨258, true, (272541/500000)⟩, ⟨245, true, (370143/1000000)⟩, ⟨89, true, (128389/250000)⟩, ⟨49, true, (108871/250000)⟩, ⟨45, true, (352901/1000000)⟩, ⟨39, true, (490337/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 72, [78, 77, 12], ⟨389, true, (83333/250000)⟩⟩, ⟨.polynomial 37, [74, 16, 71], ⟨148, true, (329707/1000000)⟩⟩, ⟨.polynomial 73, [46, 21, 71], ⟨169, true, (185871/500000)⟩⟩, ⟨.polynomial 80, [73, 22, 21], ⟨189, true, (17699/40000)⟩⟩, ⟨.polynomial 40, [40, 69], ⟨15, true, (112489/1000000)⟩⟩, ⟨.polynomial 41, [37, 46], ⟨358, true, (166349/1000000)⟩⟩, ⟨.polynomial 42, [40, 59], ⟨357, true, (178329/1000000)⟩⟩, ⟨.polynomial 74, [4, 42], ⟨149, true, (73107/500000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (73107/500000)⟩, ⟨357, true, (178329/1000000)⟩, ⟨358, true, (166349/1000000)⟩, ⟨15, true, (112489/1000000)⟩, ⟨189, true, (17699/40000)⟩, ⟨169, true, (185871/500000)⟩, ⟨148, true, (329707/1000000)⟩, ⟨389, true, (83333/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [36], ⟨135, false, (875439/1000000)⟩⟩, ⟨.polynomial 84, [10], ⟨345, false, (461599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [76, 88, 98, 41, 100, 44, 25], ⟨467, true, (143561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [77, 89, 99, 42, 16, 44, 41], ⟨469, true, (9437/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 90, 100, 43, 54, 32, 82], ⟨167, true, (118663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [77, 34, 35, 103, 101, 85, 25], ⟨678, true, (99119/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 32, 36, 25, 20, 89, 88], ⟨457, true, (74513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [76, 8, 98, 39, 75, 66], ⟨378, false, (99/250)⟩⟩]
def state38 : List Endpoint := [⟨378, false, (99/250)⟩, ⟨457, true, (74513/500000)⟩, ⟨678, true, (99119/1000000)⟩, ⟨167, true, (118663/1000000)⟩, ⟨469, true, (9437/40000)⟩, ⟨467, true, (143561/1000000)⟩, ⟨345, false, (461599/1000000)⟩, ⟨135, false, (875439/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [75, 92, 33, 40, 18, 10, 42], ⟨578, true, (210601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [75, 2, 100, 31, 109, 53, 12], ⟨17, true, (12813/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 91, 57, 32, 45, 92, 89], ⟨579, true, (26511/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [74, 2, 29, 102, 110, 48, 23], ⟨79, true, (154729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [75, 3, 30, 103, 82, 10, 100], ⟨347, false, (515369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [76, 4, 31, 104, 82, 15], ⟨357, false, (422441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [76, 40, 39, 32, 25, 97, 96], ⟨457, true, (152743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [75, 96, 43, 57, 70, 108], ⟨127, true, (159793/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (159793/1000000)⟩, ⟨457, true, (152743/1000000)⟩, ⟨357, false, (422441/1000000)⟩, ⟨347, false, (515369/1000000)⟩, ⟨79, true, (154729/1000000)⟩, ⟨579, true, (26511/250000)⟩, ⟨17, true, (12813/100000)⟩, ⟨578, true, (210601/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [3, 13, 103, 105, 49, 60, 6], ⟨16, true, (174297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [4, 14, 104, 106, 107, 45], ⟨136, true, (40931/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [5, 15, 105, 107, 16, 64], ⟨456, false, (344081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 36, 47, 20, 121, 120, 119], ⟨27, true, (56407/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [12, 14, 106, 107, 65, 36], ⟨36, true, (66037/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [64, 16, 18, 102, 75, 2], ⟨457, false, (53897/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [78, 48, 49, 100, 55, 38, 37], ⟨37, true, (249687/1000000)⟩⟩, ⟨.polynomial 75, [2, 54, 112], ⟨34, true, (404017/1000000)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (404017/1000000)⟩, ⟨37, true, (249687/1000000)⟩, ⟨457, false, (53897/200000)⟩, ⟨36, true, (66037/500000)⟩, ⟨27, true, (56407/500000)⟩, ⟨456, false, (344081/1000000)⟩, ⟨136, true, (40931/250000)⟩, ⟨16, true, (174297/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨34, true, (404017/1000000)⟩, ⟨37, true, (249687/1000000)⟩, ⟨457, false, (53897/200000)⟩, ⟨36, true, (66037/500000)⟩, ⟨27, true, (56407/500000)⟩, ⟨136, true, (40931/250000)⟩, ⟨16, true, (174297/1000000)⟩, ⟨127, true, (159793/1000000)⟩, ⟨457, true, (152743/1000000)⟩, ⟨357, false, (422441/1000000)⟩, ⟨79, true, (154729/1000000)⟩, ⟨579, true, (26511/250000)⟩, ⟨17, true, (12813/100000)⟩, ⟨578, true, (210601/1000000)⟩, ⟨378, false, (99/250)⟩, ⟨678, true, (99119/1000000)⟩, ⟨167, true, (118663/1000000)⟩, ⟨469, true, (9437/40000)⟩, ⟨467, true, (143561/1000000)⟩, ⟨345, false, (461599/1000000)⟩, ⟨135, false, (875439/1000000)⟩, ⟨149, true, (73107/500000)⟩, ⟨357, true, (178329/1000000)⟩, ⟨358, true, (166349/1000000)⟩, ⟨15, true, (112489/1000000)⟩, ⟨189, true, (17699/40000)⟩, ⟨148, true, (329707/1000000)⟩, ⟨389, true, (83333/250000)⟩, ⟨139, true, (116707/250000)⟩, ⟨157, true, (149321/1000000)⟩, ⟨278, true, (24891/100000)⟩, ⟨78, true, (34471/200000)⟩, ⟨168, true, (130903/1000000)⟩, ⟨247, true, (64589/500000)⟩, ⟨57, true, (1749/15625)⟩, ⟨789, true, (37789/200000)⟩, ⟨479, true, (47557/250000)⟩, ⟨237, true, (193247/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 41, 42, 43, 45, 46, 48, 50, 53, 56, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [3, 78, 68], ⟨38, true, (159037/500000)⟩⟩, ⟨.polynomial 47, [2, 11, 67], ⟨39, true, (62177/125000)⟩⟩, ⟨.polynomial 48, [82, 36, 10], ⟨45, true, (357679/1000000)⟩⟩, ⟨.polynomial 49, [83, 15, 66], ⟨14, true, (31413/100000)⟩⟩, ⟨.polynomial 50, [84, 14, 40], ⟨49, true, (437957/1000000)⟩⟩, ⟨.polynomial 85, [36, 15, 40], ⟨89, true, (516029/1000000)⟩⟩, ⟨.polynomial 51, [43, 79, 28], ⟨235, true, (7259/15625)⟩⟩, ⟨.polynomial 52, [40, 80, 15], ⟨245, true, (374921/1000000)⟩⟩]
def state41 : List Endpoint := [⟨245, true, (374921/1000000)⟩, ⟨235, true, (7259/15625)⟩, ⟨89, true, (516029/1000000)⟩, ⟨49, true, (437957/1000000)⟩, ⟨14, true, (31413/100000)⟩, ⟨45, true, (357679/1000000)⟩, ⟨39, true, (62177/125000)⟩, ⟨38, true, (159037/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [81, 38, 21], ⟨258, true, (552511/1000000)⟩⟩, ⟨.polynomial 54, [53, 80, 14], ⟨146, false, (619771/1000000)⟩⟩, ⟨.polynomial 55, [81, 79, 28], ⟨347, true, (329561/1000000)⟩⟩, ⟨.polynomial 56, [82, 78, 28], ⟨349, true, (16877/40000)⟩⟩, ⟨.polynomial 57, [17, 80, 44], ⟨138, true, (387627/1000000)⟩⟩, ⟨.polynomial 58, [82, 81, 28], ⟨378, true, (285119/1000000)⟩⟩, ⟨.polynomial 61, [43, 27, 74], ⟨158, true, (226461/500000)⟩⟩, ⟨.polynomial 62, [16, 83, 14, 84, 29], ⟨36, true, (133337/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (133337/1000000)⟩, ⟨158, true, (226461/500000)⟩, ⟨378, true, (285119/1000000)⟩, ⟨138, true, (387627/1000000)⟩, ⟨349, true, (16877/40000)⟩, ⟨347, true, (329561/1000000)⟩, ⟨146, false, (619771/1000000)⟩, ⟨258, true, (552511/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [81, 37, 80, 42, 54], ⟨489, true, (72321/500000)⟩⟩, ⟨.polynomial 64, [14, 78, 41, 81, 55], ⟨59, true, (71447/500000)⟩⟩, ⟨.polynomial 81, [11, 83, 10, 41, 64], ⟨345, true, (127863/1000000)⟩⟩, ⟨.polynomial 3, [11, 80, 93, 83, 57], ⟨259, true, (109193/500000)⟩⟩, ⟨.polynomial 65, [85, 81, 84, 5, 58], ⟨589, true, (165917/1000000)⟩⟩, ⟨.polynomial 5, [103, 93, 17, 60, 69], ⟨13, true, (43407/250000)⟩⟩, ⟨.polynomial 76, [55, 44, 95, 11, 24], ⟨237, true, (99607/500000)⟩⟩, ⟨.polynomial 66, [95, 101, 49, 7, 93, 29, 65], ⟨46, true, (22593/125000)⟩⟩]
def state43 : List Endpoint := [⟨46, true, (22593/125000)⟩, ⟨237, true, (99607/500000)⟩, ⟨13, true, (43407/250000)⟩, ⟨589, true, (165917/1000000)⟩, ⟨259, true, (109193/500000)⟩, ⟨345, true, (127863/1000000)⟩, ⟨59, true, (71447/500000)⟩, ⟨489, true, (72321/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 77, [25, 4, 90, 107, 22, 97, 76], ⟨79, true, (155381/1000000)⟩⟩, ⟨.polynomial 11, [14, 5, 91, 17, 13, 98, 77], ⟨479, true, (96999/500000)⟩⟩, ⟨.polynomial 12, [86, 19, 12, 100, 13, 99, 72], ⟨137, true, (214653/1000000)⟩⟩, ⟨.polynomial 13, [0, 7, 93, 101, 55, 100, 79], ⟨179, true, (81177/500000)⟩⟩, ⟨.polynomial 14, [14, 8, 55, 101, 94, 19, 80], ⟨789, true, (1921/10000)⟩⟩, ⟨.polynomial 67, [102, 57, 40, 68, 9, 2, 49], ⟨279, true, (27387/200000)⟩⟩, ⟨.polynomial 17, [93, 57, 90, 18, 56, 96, 71], ⟨478, true, (73117/500000)⟩⟩, ⟨.polynomial 19, [115, 39, 24, 111, 114, 20, 88], ⟨247, true, (65523/500000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (65523/500000)⟩, ⟨478, true, (73117/500000)⟩, ⟨279, true, (27387/200000)⟩, ⟨789, true, (1921/10000)⟩, ⟨179, true, (81177/500000)⟩, ⟨137, true, (214653/1000000)⟩, ⟨479, true, (96999/500000)⟩, ⟨79, true, (155381/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨247, true, (65523/500000)⟩, ⟨478, true, (73117/500000)⟩, ⟨279, true, (27387/200000)⟩, ⟨789, true, (1921/10000)⟩, ⟨179, true, (81177/500000)⟩, ⟨137, true, (214653/1000000)⟩, ⟨479, true, (96999/500000)⟩, ⟨79, true, (155381/1000000)⟩, ⟨46, true, (22593/125000)⟩, ⟨237, true, (99607/500000)⟩, ⟨13, true, (43407/250000)⟩, ⟨589, true, (165917/1000000)⟩, ⟨259, true, (109193/500000)⟩, ⟨345, true, (127863/1000000)⟩, ⟨59, true, (71447/500000)⟩, ⟨489, true, (72321/500000)⟩, ⟨36, true, (133337/1000000)⟩, ⟨378, true, (285119/1000000)⟩, ⟨349, true, (16877/40000)⟩, ⟨347, true, (329561/1000000)⟩, ⟨146, false, (619771/1000000)⟩, ⟨89, true, (516029/1000000)⟩, ⟨49, true, (437957/1000000)⟩, ⟨14, true, (31413/100000)⟩, ⟨39, true, (62177/125000)⟩, ⟨34, true, (404017/1000000)⟩, ⟨37, true, (249687/1000000)⟩, ⟨457, false, (53897/200000)⟩, ⟨27, true, (56407/500000)⟩, ⟨127, true, (159793/1000000)⟩, ⟨457, true, (152743/1000000)⟩, ⟨357, false, (422441/1000000)⟩, ⟨17, true, (12813/100000)⟩, ⟨578, true, (210601/1000000)⟩, ⟨167, true, (118663/1000000)⟩, ⟨345, false, (461599/1000000)⟩, ⟨357, true, (178329/1000000)⟩, ⟨189, true, (17699/40000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 26, 27, 28, 30, 32, 33, 34, 36, 39, 40, 41, 44, 45, 48, 51, 54, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [72, 78, 23, 68, 10, 62, 58], ⟨168, true, (65471/500000)⟩⟩, ⟨.polynomial 69, [19, 79, 23, 69, 25, 63, 59], ⟨689, true, (18799/125000)⟩⟩, ⟨.polynomial 24, [27, 62, 25, 19, 12, 3, 46], ⟨78, true, (8701/50000)⟩⟩, ⟨.polynomial 25, [80, 63, 78, 20, 42, 4, 47], ⟨278, true, (250179/1000000)⟩⟩, ⟨.polynomial 86, [87, 7, 77, 25, 32, 15, 49], ⟨57, true, (22863/200000)⟩⟩, ⟨.polynomial 82, [79, 8, 34, 16, 78, 42, 50], ⟨157, true, (2383/15625)⟩⟩, ⟨.polynomial 70, [22, 84, 74], ⟨38, true, (319337/1000000)⟩⟩, ⟨.polynomial 26, [33, 14, 73], ⟨39, true, (124517/250000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (124517/250000)⟩, ⟨38, true, (319337/1000000)⟩, ⟨157, true, (2383/15625)⟩, ⟨57, true, (22863/200000)⟩, ⟨278, true, (250179/1000000)⟩, ⟨78, true, (8701/50000)⟩, ⟨689, true, (18799/125000)⟩, ⟨168, true, (65471/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [88, 15, 14], ⟨49, true, (442379/1000000)⟩⟩, ⟨.polynomial 29, [6, 16, 12], ⟨89, true, (521501/1000000)⟩⟩, ⟨.polynomial 31, [10, 83, 40], ⟨245, true, (376789/1000000)⟩⟩, ⟨.polynomial 33, [84, 7, 44], ⟨258, true, (27689/50000)⟩⟩, ⟨.polynomial 34, [56, 31, 17], ⟨147, false, (332281/1000000)⟩⟩, ⟨.polynomial 83, [49, 18, 7], ⟨135, true, (272747/500000)⟩⟩, ⟨.polynomial 36, [19, 80, 18], ⟨139, true, (470007/1000000)⟩⟩, ⟨.polynomial 72, [83, 82, 13], ⟨389, true, (42049/125000)⟩⟩]
def state46 : List Endpoint := [⟨389, true, (42049/125000)⟩, ⟨139, true, (470007/1000000)⟩, ⟨135, true, (272747/500000)⟩, ⟨147, false, (332281/1000000)⟩, ⟨258, true, (27689/50000)⟩, ⟨245, true, (376789/1000000)⟩, ⟨89, true, (521501/1000000)⟩, ⟨49, true, (442379/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 37, [79, 17, 76], ⟨148, true, (166117/500000)⟩⟩, ⟨.polynomial 73, [51, 21, 76], ⟨169, true, (374017/1000000)⟩⟩, ⟨.polynomial 80, [78, 22, 21], ⟨189, true, (223727/500000)⟩⟩, ⟨.polynomial 40, [42, 74], ⟨15, true, (112583/1000000)⟩⟩, ⟨.polynomial 41, [37, 51], ⟨358, true, (167381/1000000)⟩⟩, ⟨.polynomial 42, [40, 56], ⟨357, true, (22607/125000)⟩⟩, ⟨.polynomial 74, [4, 42], ⟨149, true, (147423/1000000)⟩⟩, ⟨.polynomial 84, [36], ⟨135, false, (872137/1000000)⟩⟩]
def state47 : List Endpoint := [⟨135, false, (872137/1000000)⟩, ⟨149, true, (147423/1000000)⟩, ⟨357, true, (22607/125000)⟩, ⟨358, true, (167381/1000000)⟩, ⟨15, true, (112583/1000000)⟩, ⟨189, true, (223727/500000)⟩, ⟨169, true, (374017/1000000)⟩, ⟨148, true, (166117/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 84, [10], ⟨345, false, (227253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [81, 93, 103, 41, 105, 44, 26], ⟨467, true, (144749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [82, 94, 104, 42, 17, 44, 41], ⟨469, true, (59937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 95, 105, 43, 59, 32, 87], ⟨167, true, (118931/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [82, 34, 35, 108, 106, 90, 26], ⟨678, true, (12433/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [81, 7, 102, 38, 80, 72], ⟨378, false, (395829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [80, 96, 32, 39, 18, 9, 41], ⟨578, true, (214087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [80, 61, 104, 31, 113, 54, 11], ⟨17, true, (128241/1000000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (128241/1000000)⟩, ⟨578, true, (214087/1000000)⟩, ⟨378, false, (395829/1000000)⟩, ⟨678, true, (12433/125000)⟩, ⟨167, true, (118931/1000000)⟩, ⟨469, true, (59937/250000)⟩, ⟨467, true, (144749/1000000)⟩, ⟨345, false, (227253/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 95, 61, 32, 44, 96, 93], ⟨579, true, (1661/15625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [79, 2, 29, 106, 114, 47, 23], ⟨79, true, (78191/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [80, 3, 30, 107, 87, 9, 104], ⟨347, false, (102583/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [81, 4, 31, 108, 87, 14], ⟨357, false, (421167/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [81, 39, 38, 32, 25, 101, 100], ⟨457, true, (155197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [81, 100, 42, 56, 76, 112], ⟨127, true, (160621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [3, 12, 107, 109, 48, 61, 6], ⟨16, true, (87377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [4, 13, 108, 110, 111, 44], ⟨136, true, (164753/1000000)⟩⟩]
def state49 : List Endpoint := [⟨136, true, (164753/1000000)⟩, ⟨16, true, (87377/500000)⟩, ⟨127, true, (160621/1000000)⟩, ⟨457, true, (155197/1000000)⟩, ⟨357, false, (421167/1000000)⟩, ⟨347, false, (102583/200000)⟩, ⟨79, true, (78191/500000)⟩, ⟨579, true, (1661/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨136, true, (164753/1000000)⟩, ⟨16, true, (87377/500000)⟩, ⟨127, true, (160621/1000000)⟩, ⟨457, true, (155197/1000000)⟩, ⟨357, false, (421167/1000000)⟩, ⟨347, false, (102583/200000)⟩, ⟨79, true, (78191/500000)⟩, ⟨579, true, (1661/15625)⟩, ⟨17, true, (128241/1000000)⟩, ⟨578, true, (214087/1000000)⟩, ⟨378, false, (395829/1000000)⟩, ⟨678, true, (12433/125000)⟩, ⟨167, true, (118931/1000000)⟩, ⟨469, true, (59937/250000)⟩, ⟨467, true, (144749/1000000)⟩, ⟨345, false, (227253/500000)⟩, ⟨135, false, (872137/1000000)⟩, ⟨149, true, (147423/1000000)⟩, ⟨357, true, (22607/125000)⟩, ⟨358, true, (167381/1000000)⟩, ⟨15, true, (112583/1000000)⟩, ⟨189, true, (223727/500000)⟩, ⟨148, true, (166117/500000)⟩, ⟨389, true, (42049/125000)⟩, ⟨139, true, (470007/1000000)⟩, ⟨147, false, (332281/1000000)⟩, ⟨39, true, (124517/250000)⟩, ⟨38, true, (319337/1000000)⟩, ⟨157, true, (2383/15625)⟩, ⟨57, true, (22863/200000)⟩, ⟨278, true, (250179/1000000)⟩, ⟨78, true, (8701/50000)⟩, ⟨168, true, (65471/500000)⟩, ⟨247, true, (65523/500000)⟩, ⟨789, true, (1921/10000)⟩, ⟨179, true, (81177/500000)⟩, ⟨137, true, (214653/1000000)⟩, ⟨479, true, (96999/500000)⟩, ⟨46, true, (22593/125000)⟩, ⟨237, true, (99607/500000)⟩, ⟨13, true, (43407/250000)⟩, ⟨37, true, (249687/1000000)⟩, ⟨457, false, (53897/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 32, 33, 34, 35, 36, 37, 39, 40, 43, 44, 45, 46, 48, 49, 50, 66, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [5, 14, 74, 76, 15, 42], ⟨456, false, (6771/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [6, 15, 75, 77, 50, 26], ⟨146, false, (618897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 30, 38, 20, 91, 90, 89], ⟨27, true, (14127/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [13, 14, 76, 77, 44, 30], ⟨36, true, (33423/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [2, 16, 18, 72, 47, 3], ⟨457, false, (6647/25000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [50, 39, 40, 70, 45, 32, 31], ⟨37, true, (251641/1000000)⟩⟩, ⟨.polynomial 75, [2, 44, 82], ⟨34, true, (101859/250000)⟩⟩, ⟨.polynomial 46, [3, 90, 80], ⟨38, true, (79923/250000)⟩⟩]
def state50 : List Endpoint := [⟨38, true, (79923/250000)⟩, ⟨34, true, (101859/250000)⟩, ⟨37, true, (251641/1000000)⟩, ⟨457, false, (6647/25000)⟩, ⟨36, true, (33423/250000)⟩, ⟨27, true, (14127/125000)⟩, ⟨146, false, (618897/1000000)⟩, ⟨456, false, (6771/20000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [2, 14, 79], ⟨39, true, (501023/1000000)⟩⟩, ⟨.polynomial 48, [94, 38, 12], ⟨45, true, (22657/62500)⟩⟩, ⟨.polynomial 49, [95, 18, 78], ⟨14, true, (314241/1000000)⟩⟩, ⟨.polynomial 50, [96, 17, 48], ⟨49, true, (22169/50000)⟩⟩, ⟨.polynomial 85, [43, 18, 46], ⟨89, true, (261251/500000)⟩⟩, ⟨.polynomial 51, [52, 91, 31], ⟨235, true, (47307/100000)⟩⟩, ⟨.polynomial 52, [47, 92, 17], ⟨245, true, (379243/1000000)⟩⟩, ⟨.polynomial 53, [93, 45, 24], ⟨258, true, (278633/500000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (278633/500000)⟩, ⟨245, true, (379243/1000000)⟩, ⟨235, true, (47307/100000)⟩, ⟨89, true, (261251/500000)⟩, ⟨49, true, (22169/50000)⟩, ⟨14, true, (314241/1000000)⟩, ⟨45, true, (22657/62500)⟩, ⟨39, true, (501023/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [65, 92, 16], ⟨146, false, (309371/500000)⟩⟩, ⟨.polynomial 55, [93, 91, 31], ⟨347, true, (330749/1000000)⟩⟩, ⟨.polynomial 56, [94, 90, 31], ⟨349, true, (106437/250000)⟩⟩, ⟨.polynomial 57, [19, 92, 51], ⟨138, true, (77739/200000)⟩⟩, ⟨.polynomial 58, [94, 93, 31], ⟨378, true, (35683/125000)⟩⟩, ⟨.polynomial 61, [49, 30, 86], ⟨158, true, (459599/1000000)⟩⟩, ⟨.polynomial 62, [16, 95, 14, 96, 32], ⟨36, true, (67117/500000)⟩⟩, ⟨.polynomial 63, [93, 40, 92, 45, 66], ⟨489, true, (72889/500000)⟩⟩]
def state52 : List Endpoint := [⟨489, true, (72889/500000)⟩, ⟨36, true, (67117/500000)⟩, ⟨158, true, (459599/1000000)⟩, ⟨378, true, (35683/125000)⟩, ⟨138, true, (77739/200000)⟩, ⟨349, true, (106437/250000)⟩, ⟨347, true, (330749/1000000)⟩, ⟨146, false, (309371/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 64, [14, 90, 44, 93, 67], ⟨59, true, (144391/1000000)⟩⟩, ⟨.polynomial 81, [11, 95, 10, 44, 76], ⟨345, true, (32541/250000)⟩⟩, ⟨.polynomial 3, [11, 92, 105, 95, 69], ⟨259, true, (2197/10000)⟩⟩, ⟨.polynomial 65, [97, 93, 96, 5, 70], ⟨589, true, (83973/500000)⟩⟩, ⟨.polynomial 5, [115, 105, 17, 72, 81], ⟨13, true, (173663/1000000)⟩⟩, ⟨.polynomial 76, [62, 47, 107, 11, 24], ⟨237, true, (204829/1000000)⟩⟩, ⟨.polynomial 66, [107, 113, 52, 7, 105, 31, 77], ⟨46, true, (90863/500000)⟩⟩, ⟨.polynomial 77, [25, 4, 102, 119, 22, 109, 88], ⟨79, true, (4901/31250)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (4901/31250)⟩, ⟨46, true, (90863/500000)⟩, ⟨237, true, (204829/1000000)⟩, ⟨13, true, (173663/1000000)⟩, ⟨589, true, (83973/500000)⟩, ⟨259, true, (2197/10000)⟩, ⟨345, true, (32541/250000)⟩, ⟨59, true, (144391/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨79, true, (4901/31250)⟩, ⟨46, true, (90863/500000)⟩, ⟨237, true, (204829/1000000)⟩, ⟨13, true, (173663/1000000)⟩, ⟨589, true, (83973/500000)⟩, ⟨259, true, (2197/10000)⟩, ⟨345, true, (32541/250000)⟩, ⟨59, true, (144391/1000000)⟩, ⟨489, true, (72889/500000)⟩, ⟨36, true, (67117/500000)⟩, ⟨378, true, (35683/125000)⟩, ⟨138, true, (77739/200000)⟩, ⟨349, true, (106437/250000)⟩, ⟨347, true, (330749/1000000)⟩, ⟨146, false, (309371/500000)⟩, ⟨258, true, (278633/500000)⟩, ⟨245, true, (379243/1000000)⟩, ⟨235, true, (47307/100000)⟩, ⟨89, true, (261251/500000)⟩, ⟨49, true, (22169/50000)⟩, ⟨14, true, (314241/1000000)⟩, ⟨39, true, (501023/1000000)⟩, ⟨34, true, (101859/250000)⟩, ⟨37, true, (251641/1000000)⟩, ⟨457, false, (6647/25000)⟩, ⟨27, true, (14127/125000)⟩, ⟨127, true, (160621/1000000)⟩, ⟨457, true, (155197/1000000)⟩, ⟨357, false, (421167/1000000)⟩, ⟨579, true, (1661/15625)⟩, ⟨17, true, (128241/1000000)⟩, ⟨578, true, (214087/1000000)⟩, ⟨167, true, (118931/1000000)⟩, ⟨345, false, (227253/500000)⟩, ⟨135, false, (872137/1000000)⟩, ⟨357, true, (22607/125000)⟩, ⟨189, true, (223727/500000)⟩, ⟨148, true, (166117/500000)⟩, ⟨389, true, (42049/125000)⟩, ⟨139, true, (470007/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 34, 35, 36, 39, 40, 41, 44, 47, 48, 50, 53, 54, 55, 56, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 11, [13, 5, 67, 16, 12, 74, 53], ⟨479, true, (7837/40000)⟩⟩, ⟨.polynomial 12, [62, 18, 11, 76, 12, 75, 48], ⟨137, true, (107937/500000)⟩⟩, ⟨.polynomial 13, [0, 7, 69, 77, 41, 76, 55], ⟨179, true, (163477/1000000)⟩⟩, ⟨.polynomial 14, [13, 8, 41, 77, 70, 18, 56], ⟨789, true, (193663/1000000)⟩⟩, ⟨.polynomial 67, [78, 43, 33, 45, 9, 2, 38], ⟨279, true, (69253/500000)⟩⟩, ⟨.polynomial 17, [69, 43, 66, 17, 42, 72, 48], ⟨478, true, (73751/500000)⟩⟩, ⟨.polynomial 19, [91, 33, 23, 87, 90, 19, 64], ⟨247, true, (33111/250000)⟩⟩, ⟨.polynomial 23, [80, 86, 27, 76, 10, 70, 66], ⟨168, true, (65479/500000)⟩⟩]
def state54 : List Endpoint := [⟨168, true, (65479/500000)⟩, ⟨247, true, (33111/250000)⟩, ⟨478, true, (73751/500000)⟩, ⟨279, true, (69253/500000)⟩, ⟨789, true, (193663/1000000)⟩, ⟨179, true, (163477/1000000)⟩, ⟨137, true, (107937/500000)⟩, ⟨479, true, (7837/40000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 69, [20, 87, 27, 77, 29, 71, 67], ⟨689, true, (18977/125000)⟩⟩, ⟨.polynomial 24, [31, 70, 29, 19, 12, 3, 54], ⟨78, true, (437/2500)⟩⟩, ⟨.polynomial 25, [88, 71, 86, 20, 51, 4, 55], ⟨278, true, (250793/1000000)⟩⟩, ⟨.polynomial 86, [95, 7, 85, 29, 36, 15, 57], ⟨57, true, (28903/250000)⟩⟩, ⟨.polynomial 82, [87, 8, 38, 16, 86, 48, 58], ⟨157, true, (77091/500000)⟩⟩, ⟨.polynomial 70, [22, 92, 82], ⟨38, true, (160117/500000)⟩⟩, ⟨.polynomial 26, [37, 14, 81], ⟨39, true, (501473/1000000)⟩⟩, ⟨.polynomial 28, [96, 15, 14], ⟨49, true, (445757/1000000)⟩⟩]
def state55 : List Endpoint := [⟨49, true, (445757/1000000)⟩, ⟨39, true, (501473/1000000)⟩, ⟨38, true, (160117/500000)⟩, ⟨157, true, (77091/500000)⟩, ⟨57, true, (28903/250000)⟩, ⟨278, true, (250793/1000000)⟩, ⟨78, true, (437/2500)⟩, ⟨689, true, (18977/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 31, [9, 90, 43], ⟨245, true, (380641/1000000)⟩⟩, ⟨.polynomial 33, [91, 6, 48], ⟨258, true, (13947/25000)⟩⟩, ⟨.polynomial 34, [63, 31, 16], ⟨147, false, (20617/62500)⟩⟩, ⟨.polynomial 83, [54, 17, 6], ⟨135, true, (8608/15625)⟩⟩, ⟨.polynomial 36, [18, 87, 17], ⟨139, true, (472351/1000000)⟩⟩, ⟨.polynomial 72, [90, 89, 12], ⟨389, true, (42227/125000)⟩⟩, ⟨.polynomial 37, [86, 16, 83], ⟨148, true, (166751/500000)⟩⟩, ⟨.polynomial 73, [55, 20, 83], ⟨169, true, (23463/62500)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (23463/62500)⟩, ⟨148, true, (166751/500000)⟩, ⟨389, true, (42227/125000)⟩, ⟨139, true, (472351/1000000)⟩, ⟨135, true, (8608/15625)⟩, ⟨147, false, (20617/62500)⟩, ⟨258, true, (13947/25000)⟩, ⟨245, true, (380641/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 80, [85, 21, 20], ⟨189, true, (22507/50000)⟩⟩, ⟨.polynomial 40, [45, 81], ⟨15, true, (112623/1000000)⟩⟩, ⟨.polynomial 41, [36, 54], ⟨358, true, (167939/1000000)⟩⟩, ⟨.polynomial 42, [40, 60], ⟨357, true, (183801/1000000)⟩⟩, ⟨.polynomial 74, [4, 42], ⟨149, true, (148349/1000000)⟩⟩, ⟨.polynomial 84, [35], ⟨135, false, (217459/250000)⟩⟩, ⟨.polynomial 84, [10], ⟨345, false, (7017/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 100, 110, 40, 112, 44, 25], ⟨467, true, (72667/500000)⟩⟩]
def state57 : List Endpoint := [⟨467, true, (72667/500000)⟩, ⟨345, false, (7017/15625)⟩, ⟨135, false, (217459/250000)⟩, ⟨149, true, (148349/1000000)⟩, ⟨357, true, (183801/1000000)⟩, ⟨358, true, (167939/1000000)⟩, ⟨15, true, (112623/1000000)⟩, ⟨189, true, (22507/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 101, 111, 41, 16, 44, 40], ⟨469, true, (241699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [90, 102, 112, 42, 63, 31, 94], ⟨167, true, (119151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [89, 33, 34, 115, 113, 97, 25], ⟨678, true, (12453/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [88, 7, 109, 37, 117, 20, 42], ⟨79, true, (157429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [89, 8, 110, 38, 88, 80], ⟨378, false, (39563/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [88, 104, 32, 39, 19, 10, 41], ⟨578, true, (216101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [88, 65, 112, 31, 121, 58, 12], ⟨17, true, (128307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [88, 103, 65, 32, 44, 104, 101], ⟨579, true, (106443/1000000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (106443/1000000)⟩, ⟨17, true, (128307/1000000)⟩, ⟨578, true, (216101/1000000)⟩, ⟨378, false, (39563/100000)⟩, ⟨79, true, (157429/1000000)⟩, ⟨678, true, (12453/125000)⟩, ⟨167, true, (119151/1000000)⟩, ⟨469, true, (241699/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨579, true, (106443/1000000)⟩, ⟨17, true, (128307/1000000)⟩, ⟨578, true, (216101/1000000)⟩, ⟨378, false, (39563/100000)⟩, ⟨79, true, (157429/1000000)⟩, ⟨678, true, (12453/125000)⟩, ⟨167, true, (119151/1000000)⟩, ⟨469, true, (241699/1000000)⟩, ⟨467, true, (72667/500000)⟩, ⟨345, false, (7017/15625)⟩, ⟨135, false, (217459/250000)⟩, ⟨149, true, (148349/1000000)⟩, ⟨357, true, (183801/1000000)⟩, ⟨358, true, (167939/1000000)⟩, ⟨15, true, (112623/1000000)⟩, ⟨189, true, (22507/50000)⟩, ⟨148, true, (166751/500000)⟩, ⟨389, true, (42227/125000)⟩, ⟨139, true, (472351/1000000)⟩, ⟨147, false, (20617/62500)⟩, ⟨245, true, (380641/1000000)⟩, ⟨39, true, (501473/1000000)⟩, ⟨38, true, (160117/500000)⟩, ⟨157, true, (77091/500000)⟩, ⟨57, true, (28903/250000)⟩, ⟨278, true, (250793/1000000)⟩, ⟨78, true, (437/2500)⟩, ⟨168, true, (65479/500000)⟩, ⟨247, true, (33111/250000)⟩, ⟨279, true, (69253/500000)⟩, ⟨789, true, (193663/1000000)⟩, ⟨179, true, (163477/1000000)⟩, ⟨137, true, (107937/500000)⟩, ⟨479, true, (7837/40000)⟩, ⟨46, true, (90863/500000)⟩, ⟨237, true, (204829/1000000)⟩, ⟨13, true, (173663/1000000)⟩, ⟨347, true, (330749/1000000)⟩, ⟨37, true, (251641/1000000)⟩, ⟨457, false, (6647/25000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 41, 42, 43, 53, 63, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [47, 2, 25, 74, 54, 9, 71], ⟨347, false, (511117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [48, 3, 26, 75, 54, 14], ⟨357, false, (6571/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [48, 32, 31, 27, 22, 68, 67], ⟨457, true, (78277/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 67, 35, 40, 44, 79], ⟨127, true, (80683/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [3, 12, 74, 76, 77, 36], ⟨136, true, (33111/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [4, 13, 75, 77, 14, 44], ⟨456, false, (334039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [5, 14, 76, 78, 51, 25], ⟨146, false, (38597/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 30, 39, 19, 92, 91, 90], ⟨27, true, (113183/1000000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (113183/1000000)⟩, ⟨146, false, (38597/62500)⟩, ⟨456, false, (334039/1000000)⟩, ⟨136, true, (33111/200000)⟩, ⟨127, true, (80683/500000)⟩, ⟨457, true, (78277/500000)⟩, ⟨357, false, (6571/15625)⟩, ⟨347, false, (511117/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [11, 13, 77, 78, 46, 30], ⟨36, true, (134429/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [2, 15, 17, 73, 49, 3], ⟨457, false, (262991/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 40, 41, 71, 46, 32, 31], ⟨37, true, (63143/250000)⟩⟩, ⟨.polynomial 75, [2, 45, 83], ⟨34, true, (81831/200000)⟩⟩, ⟨.polynomial 46, [3, 91, 81], ⟨38, true, (320429/1000000)⟩⟩, ⟨.polynomial 47, [2, 17, 80], ⟨39, true, (503001/1000000)⟩⟩, ⟨.polynomial 48, [95, 38, 11], ⟨45, true, (182583/500000)⟩⟩, ⟨.polynomial 49, [96, 16, 79], ⟨14, true, (314307/1000000)⟩⟩]
def state60 : List Endpoint := [⟨14, true, (314307/1000000)⟩, ⟨45, true, (182583/500000)⟩, ⟨39, true, (503001/1000000)⟩, ⟨38, true, (320429/1000000)⟩, ⟨34, true, (81831/200000)⟩, ⟨37, true, (63143/250000)⟩, ⟨457, false, (262991/1000000)⟩, ⟨36, true, (134429/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 50, [97, 20, 49], ⟨49, true, (223177/500000)⟩⟩, ⟨.polynomial 85, [43, 21, 47], ⟨89, true, (131473/250000)⟩⟩, ⟨.polynomial 51, [53, 92, 30], ⟨235, true, (48163/100000)⟩⟩, ⟨.polynomial 52, [47, 93, 16], ⟨245, true, (190999/500000)⟩⟩, ⟨.polynomial 53, [94, 45, 22], ⟨258, true, (279947/500000)⟩⟩, ⟨.polynomial 55, [93, 91, 29], ⟨347, true, (165667/500000)⟩⟩, ⟨.polynomial 56, [94, 90, 29], ⟨349, true, (427699/1000000)⟩⟩, ⟨.polynomial 57, [18, 92, 50], ⟨138, true, (389513/1000000)⟩⟩]
def state61 : List Endpoint := [⟨138, true, (389513/1000000)⟩, ⟨349, true, (427699/1000000)⟩, ⟨347, true, (165667/500000)⟩, ⟨258, true, (279947/500000)⟩, ⟨245, true, (190999/500000)⟩, ⟨235, true, (48163/100000)⟩, ⟨89, true, (131473/250000)⟩, ⟨49, true, (223177/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 58, [94, 93, 29], ⟨378, true, (35703/125000)⟩⟩, ⟨.polynomial 61, [48, 27, 86], ⟨158, true, (463283/1000000)⟩⟩, ⟨.polynomial 62, [15, 95, 13, 96, 29], ⟨36, true, (67347/500000)⟩⟩, ⟨.polynomial 63, [93, 38, 92, 43, 67], ⟨489, true, (36611/250000)⟩⟩, ⟨.polynomial 64, [13, 90, 42, 93, 68], ⟨59, true, (14521/100000)⟩⟩, ⟨.polynomial 81, [10, 95, 9, 42, 76], ⟨345, true, (26389/200000)⟩⟩, ⟨.polynomial 3, [10, 92, 105, 95, 70], ⟨259, true, (220537/1000000)⟩⟩, ⟨.polynomial 65, [97, 93, 96, 5, 71], ⟨589, true, (84533/500000)⟩⟩]
def state62 : List Endpoint := [⟨589, true, (84533/500000)⟩, ⟨259, true, (220537/1000000)⟩, ⟨345, true, (26389/200000)⟩, ⟨59, true, (14521/100000)⟩, ⟨489, true, (36611/250000)⟩, ⟨36, true, (67347/500000)⟩, ⟨158, true, (463283/1000000)⟩, ⟨378, true, (35703/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨589, true, (84533/500000)⟩, ⟨259, true, (220537/1000000)⟩, ⟨345, true, (26389/200000)⟩, ⟨59, true, (14521/100000)⟩, ⟨489, true, (36611/250000)⟩, ⟨36, true, (67347/500000)⟩, ⟨378, true, (35703/125000)⟩, ⟨138, true, (389513/1000000)⟩, ⟨349, true, (427699/1000000)⟩, ⟨347, true, (165667/500000)⟩, ⟨258, true, (279947/500000)⟩, ⟨245, true, (190999/500000)⟩, ⟨235, true, (48163/100000)⟩, ⟨89, true, (131473/250000)⟩, ⟨49, true, (223177/500000)⟩, ⟨14, true, (314307/1000000)⟩, ⟨39, true, (503001/1000000)⟩, ⟨34, true, (81831/200000)⟩, ⟨37, true, (63143/250000)⟩, ⟨457, false, (262991/1000000)⟩, ⟨27, true, (113183/1000000)⟩, ⟨146, false, (38597/62500)⟩, ⟨127, true, (80683/500000)⟩, ⟨457, true, (78277/500000)⟩, ⟨357, false, (6571/15625)⟩, ⟨579, true, (106443/1000000)⟩, ⟨17, true, (128307/1000000)⟩, ⟨578, true, (216101/1000000)⟩, ⟨167, true, (119151/1000000)⟩, ⟨345, false, (7017/15625)⟩, ⟨135, false, (217459/250000)⟩, ⟨357, true, (183801/1000000)⟩, ⟨189, true, (22507/50000)⟩, ⟨148, true, (166751/500000)⟩, ⟨389, true, (42227/125000)⟩, ⟨139, true, (472351/1000000)⟩, ⟨247, true, (33111/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 28, 29, 30, 32, 33, 34, 38, 41, 42, 44, 47, 48, 49, 50, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 5, [80, 70, 15, 38, 46], ⟨13, true, (43421/250000)⟩⟩, ⟨.polynomial 76, [37, 32, 72, 10, 20], ⟨237, true, (209731/1000000)⟩⟩, ⟨.polynomial 77, [20, 3, 66, 83, 18, 73, 52], ⟨79, true, (157629/1000000)⟩⟩, ⟨.polynomial 11, [12, 4, 67, 14, 11, 74, 53], ⟨479, true, (39409/200000)⟩⟩, ⟨.polynomial 12, [62, 16, 10, 76, 11, 75, 48], ⟨137, true, (54249/250000)⟩⟩, ⟨.polynomial 13, [0, 6, 69, 77, 40, 76, 55], ⟨179, true, (32867/200000)⟩⟩, ⟨.polynomial 14, [12, 7, 40, 77, 70, 16, 56], ⟨789, true, (6079/31250)⟩⟩, ⟨.polynomial 67, [78, 42, 32, 45, 8, 2, 37], ⟨279, true, (6983/50000)⟩⟩]
def state63 : List Endpoint := [⟨279, true, (6983/50000)⟩, ⟨789, true, (6079/31250)⟩, ⟨179, true, (32867/200000)⟩, ⟨137, true, (54249/250000)⟩, ⟨479, true, (39409/200000)⟩, ⟨79, true, (157629/1000000)⟩, ⟨237, true, (209731/1000000)⟩, ⟨13, true, (43421/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 17, [69, 42, 66, 16, 41, 72, 48], ⟨478, true, (4629/31250)⟩⟩, ⟨.polynomial 19, [91, 32, 21, 87, 90, 18, 64], ⟨247, true, (133613/1000000)⟩⟩, ⟨.polynomial 23, [80, 86, 25, 76, 9, 70, 66], ⟨168, true, (130967/1000000)⟩⟩, ⟨.polynomial 69, [19, 87, 25, 77, 27, 71, 67], ⟨689, true, (152581/1000000)⟩⟩, ⟨.polynomial 24, [29, 70, 27, 18, 11, 3, 54], ⟨78, true, (175189/1000000)⟩⟩, ⟨.polynomial 25, [88, 71, 86, 19, 51, 4, 55], ⟨278, true, (25109/100000)⟩⟩, ⟨.polynomial 86, [95, 7, 85, 27, 34, 14, 57], ⟨57, true, (116321/1000000)⟩⟩, ⟨.polynomial 82, [87, 8, 37, 15, 86, 47, 58], ⟨157, true, (31031/200000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (31031/200000)⟩, ⟨57, true, (116321/1000000)⟩, ⟨278, true, (25109/100000)⟩, ⟨78, true, (175189/1000000)⟩, ⟨689, true, (152581/1000000)⟩, ⟨168, true, (130967/1000000)⟩, ⟨247, true, (133613/1000000)⟩, ⟨478, true, (4629/31250)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 70, [21, 92, 82], ⟨38, true, (160347/500000)⟩⟩, ⟨.polynomial 26, [35, 14, 81], ⟨39, true, (503201/1000000)⟩⟩, ⟨.polynomial 28, [96, 15, 14], ⟨49, true, (223837/500000)⟩⟩, ⟨.polynomial 31, [9, 90, 42], ⟨245, true, (383167/1000000)⟩⟩, ⟨.polynomial 33, [91, 6, 47], ⟨258, true, (560191/1000000)⟩⟩, ⟨.polynomial 34, [63, 30, 16], ⟨147, false, (65633/200000)⟩⟩, ⟨.polynomial 83, [53, 17, 6], ⟨135, true, (34747/62500)⟩⟩, ⟨.polynomial 36, [18, 87, 17], ⟨139, true, (474331/1000000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (474331/1000000)⟩, ⟨135, true, (34747/62500)⟩, ⟨147, false, (65633/200000)⟩, ⟨258, true, (560191/1000000)⟩, ⟨245, true, (383167/1000000)⟩, ⟨49, true, (223837/500000)⟩, ⟨39, true, (503201/1000000)⟩, ⟨38, true, (160347/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 72, [90, 89, 12], ⟨389, true, (338581/1000000)⟩⟩, ⟨.polynomial 37, [86, 16, 83], ⟨148, true, (20883/62500)⟩⟩, ⟨.polynomial 73, [54, 20, 83], ⟨169, true, (188243/500000)⟩⟩, ⟨.polynomial 80, [85, 21, 20], ⟨189, true, (451863/1000000)⟩⟩, ⟨.polynomial 40, [43, 81], ⟨15, true, (112647/1000000)⟩⟩, ⟨.polynomial 41, [35, 53], ⟨358, true, (168207/1000000)⟩⟩, ⟨.polynomial 42, [39, 59], ⟨357, true, (185881/1000000)⟩⟩, ⟨.polynomial 74, [4, 52], ⟨149, true, (149213/1000000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (149213/1000000)⟩, ⟨357, true, (185881/1000000)⟩, ⟨358, true, (168207/1000000)⟩, ⟨15, true, (112647/1000000)⟩, ⟨189, true, (451863/1000000)⟩, ⟨169, true, (188243/500000)⟩, ⟨148, true, (20883/62500)⟩, ⟨389, true, (338581/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 84, [34], ⟨135, false, (173611/200000)⟩⟩, ⟨.polynomial 84, [10], ⟨345, false, (27753/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 100, 110, 39, 112, 43, 25], ⟨467, true, (233/1600)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 101, 111, 40, 16, 43, 39], ⟨469, true, (48557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [90, 102, 112, 41, 62, 31, 94], ⟨167, true, (29837/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [89, 33, 34, 115, 113, 97, 25], ⟨678, true, (9971/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [88, 7, 109, 36, 117, 20, 41], ⟨79, true, (31641/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [89, 8, 110, 37, 88, 80], ⟨378, false, (395489/1000000)⟩⟩]
def state67 : List Endpoint := [⟨378, false, (395489/1000000)⟩, ⟨79, true, (31641/200000)⟩, ⟨678, true, (9971/100000)⟩, ⟨167, true, (29837/250000)⟩, ⟨469, true, (48557/200000)⟩, ⟨467, true, (233/1600)⟩, ⟨345, false, (27753/62500)⟩, ⟨135, false, (173611/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨378, false, (395489/1000000)⟩, ⟨79, true, (31641/200000)⟩, ⟨678, true, (9971/100000)⟩, ⟨167, true, (29837/250000)⟩, ⟨469, true, (48557/200000)⟩, ⟨467, true, (233/1600)⟩, ⟨345, false, (27753/62500)⟩, ⟨135, false, (173611/200000)⟩, ⟨149, true, (149213/1000000)⟩, ⟨357, true, (185881/1000000)⟩, ⟨358, true, (168207/1000000)⟩, ⟨15, true, (112647/1000000)⟩, ⟨189, true, (451863/1000000)⟩, ⟨148, true, (20883/62500)⟩, ⟨389, true, (338581/1000000)⟩, ⟨139, true, (474331/1000000)⟩, ⟨147, false, (65633/200000)⟩, ⟨258, true, (560191/1000000)⟩, ⟨245, true, (383167/1000000)⟩, ⟨39, true, (503201/1000000)⟩, ⟨38, true, (160347/500000)⟩, ⟨157, true, (31031/200000)⟩, ⟨57, true, (116321/1000000)⟩, ⟨278, true, (25109/100000)⟩, ⟨78, true, (175189/1000000)⟩, ⟨168, true, (130967/1000000)⟩, ⟨247, true, (133613/1000000)⟩, ⟨279, true, (6983/50000)⟩, ⟨789, true, (6079/31250)⟩, ⟨179, true, (32867/200000)⟩, ⟨137, true, (54249/250000)⟩, ⟨479, true, (39409/200000)⟩, ⟨237, true, (209731/1000000)⟩, ⟨13, true, (43421/250000)⟩, ⟨589, true, (84533/500000)⟩, ⟨259, true, (220537/1000000)⟩, ⟨347, true, (165667/500000)⟩, ⟨14, true, (314307/1000000)⟩, ⟨37, true, (63143/250000)⟩, ⟨457, false, (262991/1000000)⟩, ⟨127, true, (80683/500000)⟩, ⟨457, true, (78277/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 49, 55, 58, 59, 62, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [53, 69, 27, 32, 17, 10, 34], ⟨578, true, (216859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [53, 42, 77, 27, 86, 38, 12], ⟨17, true, (32089/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 68, 42, 28, 37, 69, 66], ⟨579, true, (26633/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [52, 2, 26, 79, 59, 9, 76], ⟨347, false, (127377/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [53, 3, 27, 80, 59, 14], ⟨357, false, (420243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 33, 32, 28, 23, 73, 72], ⟨457, true, (157399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 72, 36, 42, 49, 84], ⟨127, true, (162051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [3, 12, 79, 81, 82, 37], ⟨136, true, (166283/1000000)⟩⟩]
def state68 : List Endpoint := [⟨136, true, (166283/1000000)⟩, ⟨127, true, (162051/1000000)⟩, ⟨457, true, (157399/1000000)⟩, ⟨357, false, (420243/1000000)⟩, ⟨347, false, (127377/250000)⟩, ⟨579, true, (26633/250000)⟩, ⟨17, true, (32089/250000)⟩, ⟨578, true, (216859/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [4, 13, 80, 82, 14, 47], ⟨456, false, (329949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [5, 14, 81, 83, 56, 25], ⟨146, false, (616423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 31, 40, 19, 97, 96, 95], ⟨27, true, (113329/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [11, 13, 82, 83, 49, 31], ⟨36, true, (33701/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [2, 15, 17, 78, 54, 3], ⟨457, false, (260409/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [57, 41, 42, 76, 46, 33, 32], ⟨37, true, (25311/100000)⟩⟩, ⟨.polynomial 46, [2, 95, 85], ⟨38, true, (80201/250000)⟩⟩, ⟨.polynomial 47, [1, 16, 84], ⟨39, true, (100863/200000)⟩⟩]
def state69 : List Endpoint := [⟨39, true, (100863/200000)⟩, ⟨38, true, (80201/250000)⟩, ⟨37, true, (25311/100000)⟩, ⟨457, false, (260409/1000000)⟩, ⟨36, true, (33701/250000)⟩, ⟨27, true, (113329/1000000)⟩, ⟨146, false, (616423/1000000)⟩, ⟨456, false, (329949/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 48, [99, 38, 10], ⟨45, true, (1146/3125)⟩⟩, ⟨.polynomial 49, [100, 15, 83], ⟨14, true, (78589/250000)⟩⟩, ⟨.polynomial 50, [101, 19, 49], ⟨49, true, (1793/4000)⟩⟩, ⟨.polynomial 85, [43, 20, 47], ⟨89, true, (263961/500000)⟩⟩, ⟨.polynomial 51, [52, 96, 29], ⟨235, true, (122153/250000)⟩⟩, ⟨.polynomial 52, [47, 97, 15], ⟨245, true, (96003/250000)⟩⟩, ⟨.polynomial 53, [98, 45, 21], ⟨258, true, (560949/1000000)⟩⟩, ⟨.polynomial 55, [97, 95, 28], ⟨347, true, (2653/8000)⟩⟩]
def state70 : List Endpoint := [⟨347, true, (2653/8000)⟩, ⟨258, true, (560949/1000000)⟩, ⟨245, true, (96003/250000)⟩, ⟨235, true, (122153/250000)⟩, ⟨89, true, (263961/500000)⟩, ⟨49, true, (1793/4000)⟩, ⟨14, true, (78589/250000)⟩, ⟨45, true, (1146/3125)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 56, [98, 94, 28], ⟨349, true, (85757/200000)⟩⟩, ⟨.polynomial 57, [17, 96, 50], ⟨138, true, (1561/4000)⟩⟩, ⟨.polynomial 58, [98, 97, 28], ⟨378, true, (28571/100000)⟩⟩, ⟨.polynomial 61, [48, 26, 90], ⟨158, true, (232507/500000)⟩⟩, ⟨.polynomial 62, [14, 99, 13, 100, 28], ⟨36, true, (33739/250000)⟩⟩, ⟨.polynomial 63, [97, 37, 96, 42, 71], ⟨489, true, (146897/1000000)⟩⟩, ⟨.polynomial 64, [13, 94, 41, 97, 72], ⟨59, true, (145689/1000000)⟩⟩, ⟨.polynomial 81, [10, 99, 9, 41, 80], ⟨345, true, (66633/500000)⟩⟩]
def state71 : List Endpoint := [⟨345, true, (66633/500000)⟩, ⟨59, true, (145689/1000000)⟩, ⟨489, true, (146897/1000000)⟩, ⟨36, true, (33739/250000)⟩, ⟨158, true, (232507/500000)⟩, ⟨378, true, (28571/100000)⟩, ⟨138, true, (1561/4000)⟩, ⟨349, true, (85757/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨345, true, (66633/500000)⟩, ⟨59, true, (145689/1000000)⟩, ⟨489, true, (146897/1000000)⟩, ⟨36, true, (33739/250000)⟩, ⟨158, true, (232507/500000)⟩, ⟨378, true, (28571/100000)⟩, ⟨138, true, (1561/4000)⟩, ⟨349, true, (85757/200000)⟩, ⟨347, true, (2653/8000)⟩, ⟨258, true, (560949/1000000)⟩, ⟨245, true, (96003/250000)⟩, ⟨235, true, (122153/250000)⟩, ⟨89, true, (263961/500000)⟩, ⟨49, true, (1793/4000)⟩, ⟨14, true, (78589/250000)⟩, ⟨39, true, (100863/200000)⟩, ⟨37, true, (25311/100000)⟩, ⟨457, false, (260409/1000000)⟩, ⟨27, true, (113329/1000000)⟩, ⟨146, false, (616423/1000000)⟩, ⟨127, true, (162051/1000000)⟩, ⟨457, true, (157399/1000000)⟩, ⟨357, false, (420243/1000000)⟩, ⟨579, true, (26633/250000)⟩, ⟨17, true, (32089/250000)⟩, ⟨578, true, (216859/1000000)⟩, ⟨79, true, (31641/200000)⟩, ⟨167, true, (29837/250000)⟩, ⟨345, false, (27753/62500)⟩, ⟨135, false, (173611/200000)⟩, ⟨357, true, (185881/1000000)⟩, ⟨189, true, (451863/1000000)⟩, ⟨148, true, (20883/62500)⟩, ⟨389, true, (338581/1000000)⟩, ⟨139, true, (474331/1000000)⟩, ⟨247, true, (133613/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 25, 26, 27, 29, 30, 31, 33, 35, 38, 39, 41, 44, 45, 46, 47, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 3, [10, 57, 70, 60, 36], ⟨259, true, (221149/1000000)⟩⟩, ⟨.polynomial 65, [62, 58, 61, 5, 37], ⟨589, true, (21199/125000)⟩⟩, ⟨.polynomial 5, [80, 70, 16, 39, 47], ⟨13, true, (1737/10000)⟩⟩, ⟨.polynomial 76, [38, 33, 72, 11, 20], ⟨237, true, (106903/500000)⟩⟩, ⟨.polynomial 11, [12, 3, 66, 14, 11, 73, 52], ⟨479, true, (197783/1000000)⟩⟩, ⟨.polynomial 12, [61, 16, 10, 75, 11, 74, 48], ⟨137, true, (108951/500000)⟩⟩, ⟨.polynomial 13, [0, 5, 68, 76, 40, 75, 54], ⟨179, true, (82511/500000)⟩⟩, ⟨.polynomial 14, [12, 6, 40, 76, 69, 16, 55], ⟨789, true, (19501/100000)⟩⟩]
def state72 : List Endpoint := [⟨789, true, (19501/100000)⟩, ⟨179, true, (82511/500000)⟩, ⟨137, true, (108951/500000)⟩, ⟨479, true, (197783/1000000)⟩, ⟨237, true, (106903/500000)⟩, ⟨13, true, (1737/10000)⟩, ⟨589, true, (21199/125000)⟩, ⟨259, true, (221149/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 67, [77, 42, 31, 45, 7, 2, 37], ⟨279, true, (140571/1000000)⟩⟩, ⟨.polynomial 17, [68, 42, 65, 16, 41, 71, 48], ⟨478, true, (74231/500000)⟩⟩, ⟨.polynomial 19, [90, 31, 21, 86, 89, 18, 63], ⟨247, true, (134501/1000000)⟩⟩, ⟨.polynomial 23, [79, 85, 25, 75, 8, 69, 65], ⟨168, true, (5239/40000)⟩⟩, ⟨.polynomial 69, [19, 86, 25, 76, 27, 70, 66], ⟨689, true, (153057/1000000)⟩⟩, ⟨.polynomial 25, [86, 69, 84, 18, 50, 3, 54], ⟨278, true, (251249/1000000)⟩⟩, ⟨.polynomial 86, [93, 6, 83, 26, 32, 12, 56], ⟨57, true, (14591/125000)⟩⟩, ⟨.polynomial 82, [85, 7, 35, 13, 84, 46, 57], ⟨157, true, (38939/250000)⟩⟩]
def state73 : List Endpoint := [⟨157, true, (38939/250000)⟩, ⟨57, true, (14591/125000)⟩, ⟨278, true, (251249/1000000)⟩, ⟨689, true, (153057/1000000)⟩, ⟨168, true, (5239/40000)⟩, ⟨247, true, (134501/1000000)⟩, ⟨478, true, (74231/500000)⟩, ⟨279, true, (140571/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 70, [19, 90, 80], ⟨38, true, (80239/250000)⟩⟩, ⟨.polynomial 28, [93, 43, 12], ⟨49, true, (112247/250000)⟩⟩, ⟨.polynomial 31, [7, 87, 39], ⟨245, true, (3849/10000)⟩⟩, ⟨.polynomial 33, [88, 5, 44], ⟨258, true, (140277/250000)⟩⟩, ⟨.polynomial 34, [61, 28, 14], ⟨147, false, (40871/125000)⟩⟩, ⟨.polynomial 83, [51, 15, 5], ⟨135, true, (559539/1000000)⟩⟩, ⟨.polynomial 36, [16, 84, 15], ⟨139, true, (118981/250000)⟩⟩, ⟨.polynomial 72, [87, 86, 10], ⟨389, true, (339057/1000000)⟩⟩]
def state74 : List Endpoint := [⟨389, true, (339057/1000000)⟩, ⟨139, true, (118981/250000)⟩, ⟨135, true, (559539/1000000)⟩, ⟨147, false, (40871/125000)⟩, ⟨258, true, (140277/250000)⟩, ⟨245, true, (3849/10000)⟩, ⟨49, true, (112247/250000)⟩, ⟨38, true, (80239/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 37, [83, 14, 80], ⟨148, true, (167231/500000)⟩⟩, ⟨.polynomial 73, [52, 18, 80], ⟨169, true, (37737/100000)⟩⟩, ⟨.polynomial 80, [82, 19, 18], ⟨189, true, (56629/125000)⟩⟩, ⟨.polynomial 40, [41, 78], ⟨15, true, (14083/125000)⟩⟩, ⟨.polynomial 41, [33, 50], ⟨358, true, (168341/1000000)⟩⟩, ⟨.polynomial 42, [37, 57], ⟨357, true, (93839/500000)⟩⟩, ⟨.polynomial 74, [4, 49], ⟨149, true, (7499/50000)⟩⟩, ⟨.polynomial 84, [31], ⟨135, false, (433367/500000)⟩⟩]
def state75 : List Endpoint := [⟨135, false, (433367/500000)⟩, ⟨149, true, (7499/50000)⟩, ⟨357, true, (93839/500000)⟩, ⟨358, true, (168341/1000000)⟩, ⟨15, true, (14083/125000)⟩, ⟨189, true, (56629/125000)⟩, ⟨169, true, (37737/100000)⟩, ⟨148, true, (167231/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 84, [10], ⟨345, false, (440461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 97, 107, 36, 109, 41, 23], ⟨467, true, (145779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [86, 98, 108, 37, 16, 41, 36], ⟨469, true, (48697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 99, 109, 38, 59, 29, 91], ⟨167, true, (59753/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [86, 31, 62, 112, 110, 94, 23], ⟨678, true, (24941/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [85, 7, 106, 33, 114, 52, 38], ⟨79, true, (158761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [86, 8, 107, 34, 85, 78], ⟨378, false, (49421/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [85, 101, 30, 35, 19, 10, 37], ⟨578, true, (108603/500000)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (108603/500000)⟩, ⟨378, false, (49421/125000)⟩, ⟨79, true, (158761/1000000)⟩, ⟨678, true, (24941/250000)⟩, ⟨167, true, (59753/500000)⟩, ⟨469, true, (48697/200000)⟩, ⟨467, true, (145779/1000000)⟩, ⟨345, false, (440461/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨578, true, (108603/500000)⟩, ⟨378, false, (49421/125000)⟩, ⟨79, true, (158761/1000000)⟩, ⟨678, true, (24941/250000)⟩, ⟨167, true, (59753/500000)⟩, ⟨469, true, (48697/200000)⟩, ⟨467, true, (145779/1000000)⟩, ⟨345, false, (440461/1000000)⟩, ⟨135, false, (433367/500000)⟩, ⟨149, true, (7499/50000)⟩, ⟨357, true, (93839/500000)⟩, ⟨358, true, (168341/1000000)⟩, ⟨15, true, (14083/125000)⟩, ⟨189, true, (56629/125000)⟩, ⟨148, true, (167231/500000)⟩, ⟨389, true, (339057/1000000)⟩, ⟨139, true, (118981/250000)⟩, ⟨147, false, (40871/125000)⟩, ⟨245, true, (3849/10000)⟩, ⟨38, true, (80239/250000)⟩, ⟨157, true, (38939/250000)⟩, ⟨57, true, (14591/125000)⟩, ⟨278, true, (251249/1000000)⟩, ⟨168, true, (5239/40000)⟩, ⟨247, true, (134501/1000000)⟩, ⟨279, true, (140571/1000000)⟩, ⟨789, true, (19501/100000)⟩, ⟨179, true, (82511/500000)⟩, ⟨137, true, (108951/500000)⟩, ⟨479, true, (197783/1000000)⟩, ⟨237, true, (106903/500000)⟩, ⟨13, true, (1737/10000)⟩, ⟨259, true, (221149/1000000)⟩, ⟨347, true, (2653/8000)⟩, ⟨14, true, (78589/250000)⟩, ⟨39, true, (100863/200000)⟩, ⟨37, true, (25311/100000)⟩, ⟨457, false, (260409/1000000)⟩, ⟨127, true, (162051/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 48, 54, 55, 56, 57, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 61, 38, 24, 32, 62, 59], ⟨579, true, (106597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 30, 26, 25, 81, 35, 78], ⟨17, true, (257/2000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [48, 2, 24, 73, 54, 9, 70], ⟨347, false, (4067/8000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [49, 3, 25, 74, 54, 14], ⟨357, false, (420083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 30, 29, 26, 22, 67, 66], ⟨457, true, (19743/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 66, 33, 38, 45, 78], ⟨127, true, (40651/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [3, 12, 73, 75, 76, 34], ⟨136, true, (166819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [4, 13, 74, 76, 14, 44], ⟨456, false, (326947/1000000)⟩⟩]
def state77 : List Endpoint := [⟨456, false, (326947/1000000)⟩, ⟨136, true, (166819/1000000)⟩, ⟨127, true, (40651/250000)⟩, ⟨457, true, (19743/125000)⟩, ⟨357, false, (420083/1000000)⟩, ⟨347, false, (4067/8000)⟩, ⟨17, true, (257/2000)⟩, ⟨579, true, (106597/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [5, 14, 75, 77, 52, 25], ⟨146, false, (76953/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [10, 12, 75, 76, 45, 28], ⟨36, true, (67517/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [1, 14, 16, 71, 49, 2], ⟨457, false, (6463/25000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 37, 38, 69, 42, 30, 46], ⟨37, true, (253479/1000000)⟩⟩, ⟨.polynomial 46, [2, 88, 78], ⟨38, true, (160517/500000)⟩⟩, ⟨.polynomial 47, [1, 15, 77], ⟨39, true, (12631/25000)⟩⟩, ⟨.polynomial 48, [92, 35, 9], ⟨45, true, (45959/125000)⟩⟩, ⟨.polynomial 49, [93, 13, 76], ⟨14, true, (629/2000)⟩⟩]
def state78 : List Endpoint := [⟨14, true, (629/2000)⟩, ⟨45, true, (45959/125000)⟩, ⟨39, true, (12631/25000)⟩, ⟨38, true, (160517/500000)⟩, ⟨37, true, (253479/1000000)⟩, ⟨457, false, (6463/25000)⟩, ⟨36, true, (67517/500000)⟩, ⟨146, false, (76953/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 50, [94, 18, 45], ⟨49, true, (56193/125000)⟩⟩, ⟨.polynomial 51, [47, 88, 27], ⟨235, true, (123621/250000)⟩⟩, ⟨.polynomial 52, [42, 89, 13], ⟨245, true, (77089/200000)⟩⟩, ⟨.polynomial 53, [90, 41, 19], ⟨258, true, (112291/200000)⟩⟩, ⟨.polynomial 55, [89, 87, 26], ⟨347, true, (331779/1000000)⟩⟩, ⟨.polynomial 56, [90, 86, 26], ⟨349, true, (85897/200000)⟩⟩, ⟨.polynomial 57, [15, 88, 45], ⟨138, true, (195397/500000)⟩⟩, ⟨.polynomial 58, [90, 89, 26], ⟨378, true, (71441/250000)⟩⟩]
def state79 : List Endpoint := [⟨378, true, (71441/250000)⟩, ⟨138, true, (195397/500000)⟩, ⟨349, true, (85897/200000)⟩, ⟨347, true, (331779/1000000)⟩, ⟨258, true, (112291/200000)⟩, ⟨245, true, (77089/200000)⟩, ⟨235, true, (123621/250000)⟩, ⟨49, true, (56193/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 61, [44, 24, 82], ⟨158, true, (232981/500000)⟩⟩, ⟨.polynomial 62, [13, 91, 12, 92, 26], ⟨36, true, (135139/1000000)⟩⟩, ⟨.polynomial 63, [89, 35, 88, 40, 65], ⟨489, true, (4601/31250)⟩⟩, ⟨.polynomial 64, [12, 86, 39, 89, 66], ⟨59, true, (2281/15625)⟩⟩, ⟨.polynomial 81, [10, 91, 9, 39, 74], ⟨345, true, (67141/500000)⟩⟩, ⟨.polynomial 3, [10, 88, 101, 91, 68], ⟨259, true, (44317/200000)⟩⟩, ⟨.polynomial 65, [93, 89, 92, 5, 69], ⟨589, true, (4247/25000)⟩⟩, ⟨.polynomial 5, [111, 101, 15, 71, 79], ⟨13, true, (86873/500000)⟩⟩]
def state80 : List Endpoint := [⟨13, true, (86873/500000)⟩, ⟨589, true, (4247/25000)⟩, ⟨259, true, (44317/200000)⟩, ⟨345, true, (67141/500000)⟩, ⟨59, true, (2281/15625)⟩, ⟨489, true, (4601/31250)⟩, ⟨36, true, (135139/1000000)⟩, ⟨158, true, (232981/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨13, true, (86873/500000)⟩, ⟨589, true, (4247/25000)⟩, ⟨259, true, (44317/200000)⟩, ⟨345, true, (67141/500000)⟩, ⟨59, true, (2281/15625)⟩, ⟨489, true, (4601/31250)⟩, ⟨36, true, (135139/1000000)⟩, ⟨378, true, (71441/250000)⟩, ⟨138, true, (195397/500000)⟩, ⟨349, true, (85897/200000)⟩, ⟨347, true, (331779/1000000)⟩, ⟨258, true, (112291/200000)⟩, ⟨245, true, (77089/200000)⟩, ⟨235, true, (123621/250000)⟩, ⟨49, true, (56193/125000)⟩, ⟨14, true, (629/2000)⟩, ⟨39, true, (12631/25000)⟩, ⟨37, true, (253479/1000000)⟩, ⟨457, false, (6463/25000)⟩, ⟨127, true, (40651/250000)⟩, ⟨457, true, (19743/125000)⟩, ⟨357, false, (420083/1000000)⟩, ⟨17, true, (257/2000)⟩, ⟨579, true, (106597/1000000)⟩, ⟨578, true, (108603/500000)⟩, ⟨79, true, (158761/1000000)⟩, ⟨678, true, (24941/250000)⟩, ⟨167, true, (59753/500000)⟩, ⟨467, true, (145779/1000000)⟩, ⟨345, false, (440461/1000000)⟩, ⟨135, false, (433367/500000)⟩, ⟨357, true, (93839/500000)⟩, ⟨189, true, (56629/125000)⟩, ⟨148, true, (167231/500000)⟩, ⟨389, true, (339057/1000000)⟩, ⟨139, true, (118981/250000)⟩, ⟨247, true, (134501/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26009136967/31500500000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 26, 27, 28, 30, 31, 32, 34, 35, 36, 38, 39, 40, 42, 45, 46, 47, 48, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 76, [36, 31, 69, 10, 18], ⟨237, true, (108499/500000)⟩⟩, ⟨.polynomial 11, [11, 3, 63, 13, 10, 70, 50], ⟨479, true, (49571/250000)⟩⟩, ⟨.polynomial 12, [58, 15, 9, 72, 10, 71, 46], ⟨137, true, (218647/1000000)⟩⟩, ⟨.polynomial 13, [0, 5, 65, 73, 38, 72, 52], ⟨179, true, (33113/200000)⟩⟩, ⟨.polynomial 14, [11, 6, 38, 73, 66, 15, 53], ⟨789, true, (195313/1000000)⟩⟩, ⟨.polynomial 67, [74, 40, 28, 43, 7, 2, 35], ⟨279, true, (141277/1000000)⟩⟩, ⟨.polynomial 17, [65, 40, 62, 15, 39, 68, 46], ⟨478, true, (29733/200000)⟩⟩, ⟨.polynomial 19, [87, 27, 20, 83, 86, 17, 60], ⟨247, true, (135213/1000000)⟩⟩]
def state81 : List Endpoint := [⟨247, true, (135213/1000000)⟩, ⟨478, true, (29733/200000)⟩, ⟨279, true, (141277/1000000)⟩, ⟨789, true, (195313/1000000)⟩, ⟨179, true, (33113/200000)⟩, ⟨137, true, (218647/1000000)⟩, ⟨479, true, (49571/250000)⟩, ⟨237, true, (108499/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 21, [81, 35, 79, 73, 46, 36, 50], ⟨267, true, (17651/125000)⟩⟩, ⟨.polynomial 87, [20, 64, 10, 0, 11, 35, 52], ⟨567, true, (56081/500000)⟩⟩, ⟨.polynomial 23, [78, 84, 25, 74, 10, 68, 64], ⟨168, true, (32749/250000)⟩⟩, ⟨.polynomial 69, [20, 85, 25, 75, 27, 69, 65], ⟨689, true, (7669/50000)⟩⟩, ⟨.polynomial 25, [85, 68, 83, 19, 50, 5, 54], ⟨278, true, (251347/1000000)⟩⟩, ⟨.polynomial 82, [83, 8, 32, 14, 82, 45, 56], ⟨157, true, (156159/1000000)⟩⟩, ⟨.polynomial 70, [20, 88, 78], ⟨38, true, (321139/1000000)⟩⟩, ⟨.polynomial 28, [91, 40, 13], ⟨49, true, (90009/200000)⟩⟩]
def state82 : List Endpoint := [⟨49, true, (90009/200000)⟩, ⟨38, true, (321139/1000000)⟩, ⟨157, true, (156159/1000000)⟩, ⟨278, true, (251347/1000000)⟩, ⟨689, true, (7669/50000)⟩, ⟨168, true, (32749/250000)⟩, ⟨567, true, (56081/500000)⟩, ⟨267, true, (17651/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 31, [8, 85, 36], ⟨245, true, (386157/1000000)⟩⟩, ⟨.polynomial 33, [86, 4, 41], ⟨258, true, (561553/1000000)⟩⟩, ⟨.polynomial 34, [60, 28, 15], ⟨147, false, (326069/1000000)⟩⟩, ⟨.polynomial 83, [50, 16, 5], ⟨135, true, (140621/250000)⟩⟩, ⟨.polynomial 36, [17, 82, 16], ⟨139, true, (119303/250000)⟩⟩, ⟨.polynomial 72, [85, 84, 9], ⟨389, true, (16969/50000)⟩⟩, ⟨.polynomial 37, [81, 15, 78], ⟨148, true, (66933/200000)⟩⟩, ⟨.polynomial 80, [79, 19, 18], ⟨189, true, (226939/500000)⟩⟩]
def state83 : List Endpoint := [⟨189, true, (226939/500000)⟩, ⟨148, true, (66933/200000)⟩, ⟨389, true, (16969/50000)⟩, ⟨139, true, (119303/250000)⟩, ⟨135, true, (140621/250000)⟩, ⟨147, false, (326069/1000000)⟩, ⟨258, true, (561553/1000000)⟩, ⟨245, true, (386157/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 41, [31, 45], ⟨358, true, (84209/500000)⟩⟩, ⟨.polynomial 42, [35, 54], ⟨357, true, (2952/15625)⟩⟩, ⟨.polynomial 84, [29], ⟨135, false, (432859/500000)⟩⟩, ⟨.polynomial 84, [7], ⟨345, false, (109379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [80, 92, 102, 34, 104, 38, 21], ⟨467, true, (145871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [81, 93, 103, 35, 13, 38, 34], ⟨469, true, (243999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [82, 94, 104, 36, 52, 27, 86], ⟨167, true, (119653/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [82, 29, 56, 107, 105, 89, 19], ⟨678, true, (499/5000)⟩⟩]
def state84 : List Endpoint := [⟨678, true, (499/5000)⟩, ⟨167, true, (119653/1000000)⟩, ⟨469, true, (243999/1000000)⟩, ⟨467, true, (145871/1000000)⟩, ⟨345, false, (109379/250000)⟩, ⟨135, false, (432859/500000)⟩, ⟨357, true, (2952/15625)⟩, ⟨358, true, (84209/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨678, true, (499/5000)⟩, ⟨167, true, (119653/1000000)⟩, ⟨469, true, (243999/1000000)⟩, ⟨467, true, (145871/1000000)⟩, ⟨345, false, (109379/250000)⟩, ⟨135, false, (432859/500000)⟩, ⟨357, true, (2952/15625)⟩, ⟨358, true, (84209/500000)⟩, ⟨189, true, (226939/500000)⟩, ⟨148, true, (66933/200000)⟩, ⟨389, true, (16969/50000)⟩, ⟨139, true, (119303/250000)⟩, ⟨147, false, (326069/1000000)⟩, ⟨258, true, (561553/1000000)⟩, ⟨245, true, (386157/1000000)⟩, ⟨38, true, (321139/1000000)⟩, ⟨157, true, (156159/1000000)⟩, ⟨278, true, (251347/1000000)⟩, ⟨168, true, (32749/250000)⟩, ⟨567, true, (56081/500000)⟩, ⟨247, true, (135213/1000000)⟩, ⟨279, true, (141277/1000000)⟩, ⟨789, true, (195313/1000000)⟩, ⟨179, true, (33113/200000)⟩, ⟨137, true, (218647/1000000)⟩, ⟨479, true, (49571/250000)⟩, ⟨237, true, (108499/500000)⟩, ⟨13, true, (86873/500000)⟩, ⟨589, true, (4247/25000)⟩, ⟨259, true, (44317/200000)⟩, ⟨59, true, (2281/15625)⟩, ⟨347, true, (331779/1000000)⟩, ⟨14, true, (629/2000)⟩, ⟨39, true, (12631/25000)⟩, ⟨37, true, (253479/1000000)⟩, ⟨457, false, (6463/25000)⟩, ⟨127, true, (40651/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104082111/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 42, 47, 48, 49, 50, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [49, 6, 66, 26, 74, 33, 30], ⟨79, true, (159183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [50, 7, 67, 27, 49, 42], ⟨378, false, (395283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [49, 61, 23, 28, 15, 9, 30], ⟨578, true, (108697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 59, 39, 23, 32, 60, 58], ⟨579, true, (106643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 29, 25, 24, 79, 36, 76], ⟨17, true, (64351/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [49, 2, 22, 71, 55, 9, 68], ⟨347, false, (507453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 28, 27, 23, 20, 64, 63], ⟨457, true, (6333/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 63, 31, 38, 45, 75], ⟨127, true, (81529/500000)⟩⟩]
def state85 : List Endpoint := [⟨127, true, (81529/500000)⟩, ⟨457, true, (6333/40000)⟩, ⟨347, false, (507453/1000000)⟩, ⟨17, true, (64351/500000)⟩, ⟨579, true, (106643/1000000)⟩, ⟨578, true, (108697/500000)⟩, ⟨378, false, (395283/1000000)⟩, ⟨79, true, (159183/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [2, 11, 70, 72, 73, 32], ⟨136, true, (167259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [3, 12, 71, 73, 13, 44], ⟨456, false, (324529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [4, 13, 72, 74, 52, 22], ⟨146, false, (307493/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [9, 11, 72, 73, 45, 26], ⟨36, true, (16899/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [1, 13, 15, 68, 49, 2], ⟨457, false, (256993/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 35, 36, 67, 40, 28, 46], ⟨37, true, (7931/31250)⟩⟩, ⟨.polynomial 46, [2, 85, 75], ⟨38, true, (40149/125000)⟩⟩, ⟨.polynomial 49, [88, 10, 71], ⟨14, true, (157351/500000)⟩⟩]
def state86 : List Endpoint := [⟨14, true, (157351/500000)⟩, ⟨38, true, (40149/125000)⟩, ⟨37, true, (7931/31250)⟩, ⟨457, false, (256993/1000000)⟩, ⟨36, true, (16899/125000)⟩, ⟨146, false, (307493/500000)⟩, ⟨456, false, (324529/1000000)⟩, ⟨136, true, (167259/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨14, true, (157351/500000)⟩, ⟨38, true, (40149/125000)⟩, ⟨37, true, (7931/31250)⟩, ⟨457, false, (256993/1000000)⟩, ⟨136, true, (167259/1000000)⟩, ⟨127, true, (81529/500000)⟩, ⟨457, true, (6333/40000)⟩, ⟨579, true, (106643/1000000)⟩, ⟨578, true, (108697/500000)⟩, ⟨378, false, (395283/1000000)⟩, ⟨79, true, (159183/1000000)⟩, ⟨678, true, (499/5000)⟩, ⟨167, true, (119653/1000000)⟩, ⟨469, true, (243999/1000000)⟩, ⟨467, true, (145871/1000000)⟩, ⟨135, false, (432859/500000)⟩, ⟨357, true, (2952/15625)⟩, ⟨189, true, (226939/500000)⟩, ⟨148, true, (66933/200000)⟩, ⟨389, true, (16969/50000)⟩, ⟨139, true, (119303/250000)⟩, ⟨157, true, (156159/1000000)⟩, ⟨278, true, (251347/1000000)⟩, ⟨168, true, (32749/250000)⟩, ⟨567, true, (56081/500000)⟩, ⟨247, true, (135213/1000000)⟩, ⟨237, true, (108499/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 32, 33, 34, 35, 36, 42, 53, 54, 56, 58, 59, 60, 61, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 51, [26, 50, 16], ⟨235, true, (249463/500000)⟩⟩, ⟨.polynomial 52, [26, 51, 7], ⟨245, true, (193269/500000)⟩⟩, ⟨.polynomial 53, [52, 24, 10], ⟨258, true, (561741/1000000)⟩⟩, ⟨.polynomial 55, [51, 49, 17], ⟨347, true, (331871/1000000)⟩⟩, ⟨.polynomial 56, [52, 48, 17], ⟨349, true, (429999/1000000)⟩⟩, ⟨.polynomial 57, [9, 50, 28], ⟨138, true, (78251/200000)⟩⟩, ⟨.polynomial 58, [52, 51, 17], ⟨378, true, (1429/5000)⟩⟩, ⟨.polynomial 61, [28, 15, 45], ⟨158, true, (466553/1000000)⟩⟩]
def state87 : List Endpoint := [⟨158, true, (466553/1000000)⟩, ⟨378, true, (1429/5000)⟩, ⟨138, true, (78251/200000)⟩, ⟨349, true, (429999/1000000)⟩, ⟨347, true, (331871/1000000)⟩, ⟨258, true, (561741/1000000)⟩, ⟨245, true, (193269/500000)⟩, ⟨235, true, (249463/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 62, [10, 53, 9, 54, 17], ⟨36, true, (135279/1000000)⟩⟩, ⟨.polynomial 3, [7, 48, 60, 50, 36], ⟨259, true, (221917/1000000)⟩⟩, ⟨.polynomial 65, [52, 49, 51, 2, 37], ⟨589, true, (8503/50000)⟩⟩, ⟨.polynomial 76, [36, 27, 61, 7, 14], ⟨237, true, (109749/500000)⟩⟩, ⟨.polynomial 11, [8, 2, 55, 10, 7, 62, 46], ⟨479, true, (3104/15625)⟩⟩, ⟨.polynomial 12, [51, 12, 6, 64, 7, 63, 45], ⟨137, true, (109607/500000)⟩⟩, ⟨.polynomial 13, [0, 4, 57, 65, 34, 64, 48], ⟨179, true, (165987/1000000)⟩⟩, ⟨.polynomial 14, [8, 5, 34, 65, 58, 12, 49], ⟨789, true, (7821/40000)⟩⟩]
def state88 : List Endpoint := [⟨789, true, (7821/40000)⟩, ⟨179, true, (165987/1000000)⟩, ⟨137, true, (109607/500000)⟩, ⟨479, true, (3104/15625)⟩, ⟨237, true, (109749/500000)⟩, ⟨589, true, (8503/50000)⟩, ⟨259, true, (221917/1000000)⟩, ⟨36, true, (135279/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 67, [66, 36, 23, 44, 6, 2, 31], ⟨279, true, (70913/500000)⟩⟩, ⟨.polynomial 17, [57, 36, 55, 12, 35, 60, 46], ⟨478, true, (29761/200000)⟩⟩, ⟨.polynomial 19, [78, 24, 17, 75, 77, 14, 54], ⟨247, true, (135743/1000000)⟩⟩, ⟨.polynomial 88, [18, 31, 70, 65, 47, 43, 34], ⟨267, true, (7101/50000)⟩⟩, ⟨.polynomial 87, [17, 57, 9, 0, 10, 31, 51], ⟨567, true, (56213/500000)⟩⟩, ⟨.polynomial 25, [75, 59, 73, 14, 49, 3, 51], ⟨278, true, (251413/1000000)⟩⟩, ⟨.polynomial 82, [73, 6, 27, 11, 72, 39, 53], ⟨157, true, (156453/1000000)⟩⟩, ⟨.polynomial 70, [14, 78, 68], ⟨38, true, (321279/1000000)⟩⟩]
def state89 : List Endpoint := [⟨38, true, (321279/1000000)⟩, ⟨157, true, (156453/1000000)⟩, ⟨278, true, (251413/1000000)⟩, ⟨567, true, (56213/500000)⟩, ⟨267, true, (7101/50000)⟩, ⟨247, true, (135743/1000000)⟩, ⟨478, true, (29761/200000)⟩, ⟨279, true, (70913/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨38, true, (321279/1000000)⟩, ⟨157, true, (156453/1000000)⟩, ⟨278, true, (251413/1000000)⟩, ⟨567, true, (56213/500000)⟩, ⟨267, true, (7101/50000)⟩, ⟨247, true, (135743/1000000)⟩, ⟨478, true, (29761/200000)⟩, ⟨279, true, (70913/500000)⟩, ⟨789, true, (7821/40000)⟩, ⟨179, true, (165987/1000000)⟩, ⟨137, true, (109607/500000)⟩, ⟨479, true, (3104/15625)⟩, ⟨237, true, (109749/500000)⟩, ⟨36, true, (135279/1000000)⟩, ⟨378, true, (1429/5000)⟩, ⟨349, true, (429999/1000000)⟩, ⟨347, true, (331871/1000000)⟩, ⟨14, true, (157351/500000)⟩, ⟨578, true, (108697/500000)⟩, ⟨79, true, (159183/1000000)⟩, ⟨357, true, (2952/15625)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 24, 32, 34, 40, 57, 59, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 77, 79, 80, 81, 82, 84] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 28, [36, 19, 11], ⟨49, true, (450839/1000000)⟩⟩, ⟨.polynomial 30, [13, 33, 21], ⟨235, true, (250713/500000)⟩⟩, ⟨.polynomial 32, [34, 6, 5], ⟨256, true, (173723/500000)⟩⟩, ⟨.polynomial 33, [35, 5, 21], ⟨258, true, (561807/1000000)⟩⟩, ⟨.polynomial 36, [14, 30, 13], ⟨139, true, (478201/1000000)⟩⟩, ⟨.polynomial 37, [30, 11, 28], ⟨148, true, (66961/200000)⟩⟩, ⟨.polynomial 89, [7, 24, 29], ⟨158, true, (466847/1000000)⟩⟩, ⟨.polynomial 80, [30, 16, 15], ⟨189, true, (28407/62500)⟩⟩]
def state90 : List Endpoint := [⟨189, true, (28407/62500)⟩, ⟨158, true, (466847/1000000)⟩, ⟨148, true, (66961/200000)⟩, ⟨139, true, (478201/1000000)⟩, ⟨258, true, (561807/1000000)⟩, ⟨256, true, (173723/500000)⟩, ⟨235, true, (250713/500000)⟩, ⟨49, true, (450839/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [30, 35, 42, 21, 25, 39, 2], ⟨146, true, (382273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [30, 20, 16, 14, 46, 26, 44], ⟨17, true, (128873/1000000)⟩⟩]
def state91 : List Endpoint := [⟨17, true, (128873/1000000)⟩, ⟨146, true, (382273/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-450839/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-157351/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-250713/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-561807/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-429999/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-478201/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-66961/200000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-466847/1000000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-28407/62500),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-128873/1000000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-331871/1000000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-156453/1000000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-382273/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-173723/500000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-3104/15625),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-321279/1000000),[])]
def factor33 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-1429/5000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2]),(-1,[4])]
def factor37 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨49, true, (450839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((450839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (157351/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((157351/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (250713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((250713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (561807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((561807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (429999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((429999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (478201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((478201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (66961/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((66961/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (466847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((466847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (28407/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((28407/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (128873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((128873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (331871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((331871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (156453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((156453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (382273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((382273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (173723/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((173723/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (3104/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((3104/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨38, true, (321279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((321279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (1429/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((1429/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((126571/1000000),(539977/1000000)), ((127161/1000000),(362839/1000000)), ((628213/1000000),(172267/200000)), ((298001/500000),(428961/500000)), ((298001/500000),(172267/200000)), ((298001/500000),(428961/500000)), ((634239/1000000),(205827/250000)), ((126571/1000000),(215297/500000)), ((213277/500000),(73789/125000)), ((226051/500000),(710657/1000000)), ((176127/200000),1), ((46969/250000),(102829/200000)), ((206767/1000000),(560493/1000000)), ((102141/125000),1)]

def box0 : Box := [((31/251),(561793/1000000)), ((31/251),(375069/1000000)), ((624931/1000000),(220/251)), ((584471/1000000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((208987/500000),(840527/1000000)), ((31/251),(497061/1000000)), ((31/251),(76951/125000)), ((193917/500000),(156699/200000)), ((391943/500000),1), ((31/251),(550699/1000000)), ((31/251),(562261/1000000)), ((356487/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(113677/200000)⟩, ⟨1,0,false,(561793/1000000)⟩, ⟨2,1,false,(375069/1000000)⟩, ⟨2,2,true,(624931/1000000)⟩, ⟨3,10,true,(736133/1000000)⟩, ⟨4,10,true,(391943/500000)⟩, ⟨5,12,false,(562261/1000000)⟩, ⟨6,3,true,(584471/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(561793/1000000)), ((31/251),(375069/1000000)), ((624931/1000000),(220/251)), ((584471/1000000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(875083/1000000)), ((208987/500000),(84043/100000)), ((31/251),(497061/1000000)), ((17147/100000),(76951/125000)), ((193917/500000),(156699/200000)), ((391943/500000),1), ((31/251),(106579/200000)), ((132001/1000000),(562261/1000000)), ((379069/500000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(132001/1000000)⟩, ⟨7,13,true,(368691/500000)⟩, ⟨8,11,false,(54169/100000)⟩, ⟨9,11,false,(106579/200000)⟩, ⟨10,13,true,(379069/500000)⟩, ⟨11,5,false,(875083/1000000)⟩, ⟨12,6,false,(84043/100000)⟩, ⟨13,8,true,(17147/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(561793/1000000)), ((31/251),(375069/1000000)), ((624931/1000000),(220/251)), ((584471/1000000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(875083/1000000)), ((130443/250000),(84043/100000)), ((31/251),(91343/200000)), ((376091/1000000),(608261/1000000)), ((193917/500000),(736403/1000000)), ((391943/500000),1), ((31/251),(106579/200000)), ((132001/1000000),(562261/1000000)), ((379069/500000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(608261/1000000)⟩, ⟨15,9,false,(391637/500000)⟩, ⟨16,7,false,(123499/250000)⟩, ⟨17,9,false,(391471/500000)⟩, ⟨18,7,false,(91343/200000)⟩, ⟨19,8,true,(376091/1000000)⟩, ⟨20,6,true,(130443/250000)⟩, ⟨21,9,false,(736403/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(561793/1000000)), ((61873/500000),(375069/1000000)), ((624931/1000000),(876261/1000000)), ((584471/1000000),(218761/250000)), ((584471/1000000),(876261/1000000)), ((584471/1000000),(218761/250000)), ((130443/250000),(84043/100000)), ((31/251),(91343/200000)), ((376091/1000000),(608261/1000000)), ((193917/500000),(736403/1000000)), ((391943/500000),1), ((31/251),(106579/200000)), ((132001/1000000),(562261/1000000)), ((379069/500000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(875083/1000000)⟩, ⟨22,5,true,(584471/1000000)⟩, ⟨23,2,false,(876261/1000000)⟩, ⟨24,4,false,(876261/1000000)⟩, ⟨25,3,false,(218761/250000)⟩, ⟨26,5,false,(218761/250000)⟩, ⟨27,1,true,(61873/500000)⟩, ⟨28,4,true,(584471/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24717/200000),(33987/62500)), ((123759/1000000),(74967/200000)), ((125037/200000),(173357/200000)), ((584471/1000000),(218761/250000)), ((584471/1000000),(876261/1000000)), ((584471/1000000),(218761/250000)), ((130443/250000),(84043/100000)), ((31/251),(91343/200000)), ((376091/1000000),(608261/1000000)), ((449859/1000000),(736403/1000000)), ((391943/500000),1), ((5529/31250),(106579/200000)), ((132001/1000000),(562261/1000000)), ((379069/500000),1)]
def cutGroup4 : List Cut := [⟨29,9,true,(449859/1000000)⟩, ⟨30,0,true,(24717/200000)⟩, ⟨31,1,true,(123759/1000000)⟩, ⟨32,11,true,(5529/31250)⟩, ⟨0,0,false,(33987/62500)⟩, ⟨2,1,false,(74967/200000)⟩, ⟨2,2,true,(125037/200000)⟩, ⟨4,2,false,(173357/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24717/200000),(33987/62500)), ((123759/1000000),(74967/200000)), ((125037/200000),(173357/200000)), ((585459/1000000),(218761/250000)), ((584471/1000000),(876261/1000000)), ((584471/1000000),(172417/200000)), ((130443/250000),(84043/100000)), ((31/251),(91343/200000)), ((376091/1000000),(608261/1000000)), ((449859/1000000),(736403/1000000)), ((3229/4000),1), ((5529/31250),(257561/500000)), ((201937/1000000),(562121/1000000)), ((404947/500000),1)]
def cutGroup5 : List Cut := [⟨4,10,true,(3229/4000)⟩, ⟨5,12,false,(562121/1000000)⟩, ⟨6,3,true,(585459/1000000)⟩, ⟨7,12,true,(201937/1000000)⟩, ⟨9,11,false,(525907/1000000)⟩, ⟨10,11,false,(257561/500000)⟩, ⟨10,13,true,(404947/500000)⟩, ⟨11,5,false,(172417/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24717/200000),(33987/62500)), ((123759/1000000),(74967/200000)), ((125037/200000),(173357/200000)), ((585459/1000000),(218761/250000)), ((584471/1000000),(876261/1000000)), ((584471/1000000),(172417/200000)), ((35959/62500),(166007/200000)), ((125163/1000000),(434297/1000000)), ((212007/500000),(37477/62500)), ((449859/1000000),(736403/1000000)), ((839043/1000000),1), ((5529/31250),(257561/500000)), ((201937/1000000),(562121/1000000)), ((404947/500000),1)]
def cutGroup6 : List Cut := [⟨33,7,true,(125163/1000000)⟩, ⟨12,6,false,(166007/200000)⟩, ⟨34,8,false,(60619/100000)⟩, ⟨34,10,true,(839043/1000000)⟩, ⟨14,8,false,(37477/62500)⟩, ⟨35,6,true,(35959/62500)⟩, ⟨18,7,false,(434297/1000000)⟩, ⟨19,8,true,(212007/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125163/1000000),(33987/62500)), ((123759/1000000),(74967/200000)), ((125037/200000),(172853/200000)), ((585459/1000000),(859587/1000000)), ((584471/1000000),(172853/200000)), ((585459/1000000),(172417/200000)), ((35959/62500),(166007/200000)), ((125163/1000000),(434297/1000000)), ((212007/500000),(37477/62500)), ((449859/1000000),(358153/500000)), ((839043/1000000),1), ((5529/31250),(257561/500000)), ((201937/1000000),(562121/1000000)), ((404947/500000),1)]
def cutGroup7 : List Cut := [⟨21,9,false,(358153/500000)⟩, ⟨22,3,false,(172417/200000)⟩, ⟨22,5,true,(585459/1000000)⟩, ⟨36,4,false,(173357/200000)⟩, ⟨37,0,true,(125163/1000000)⟩, ⟨23,2,false,(172853/200000)⟩, ⟨24,4,false,(172853/200000)⟩, ⟨25,3,false,(859587/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63039/500000),(33987/62500)), ((126787/1000000),(74967/200000)), ((125037/200000),(172853/200000)), ((585459/1000000),(859587/1000000)), ((585459/1000000),(172853/200000)), ((585459/1000000),(859587/1000000)), ((35959/62500),(166007/200000)), ((125163/1000000),(434297/1000000)), ((212007/500000),(118721/200000)), ((450797/1000000),(358153/500000)), ((839043/1000000),1), ((46969/250000),(257561/500000)), ((201937/1000000),(562121/1000000)), ((404947/500000),1)]
def cutGroup8 : List Cut := [⟨26,5,false,(859587/1000000)⟩, ⟨27,1,true,(126629/1000000)⟩, ⟨28,4,true,(585459/1000000)⟩, ⟨29,9,true,(450797/1000000)⟩, ⟨38,8,false,(118721/200000)⟩, ⟨30,0,true,(63039/500000)⟩, ⟨31,1,true,(126787/1000000)⟩, ⟨32,11,true,(46969/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63039/500000),(539977/1000000)), ((126787/1000000),(362839/1000000)), ((628213/1000000),(215387/250000)), ((298001/500000),(859587/1000000)), ((585459/1000000),(172853/200000)), ((585459/1000000),(859587/1000000)), ((35959/62500),(166007/200000)), ((125163/1000000),(434297/1000000)), ((212007/500000),(118721/200000)), ((450797/1000000),(358153/500000)), ((839043/1000000),1), ((46969/250000),(102829/200000)), ((206767/1000000),(560493/1000000)), ((404947/500000),1)]
def cutGroup9 : List Cut := [⟨0,0,false,(539977/1000000)⟩, ⟨2,1,false,(362839/1000000)⟩, ⟨2,2,true,(628213/1000000)⟩, ⟨4,2,false,(215387/250000)⟩, ⟨5,12,false,(560493/1000000)⟩, ⟨6,3,true,(298001/500000)⟩, ⟨7,12,true,(206767/1000000)⟩, ⟨10,11,false,(102829/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63039/500000),(539977/1000000)), ((126787/1000000),(362839/1000000)), ((628213/1000000),(215387/250000)), ((298001/500000),(859587/1000000)), ((585459/1000000),(172853/200000)), ((585459/1000000),(171711/200000)), ((634239/1000000),(205827/250000)), ((126571/1000000),(215297/500000)), ((212007/500000),(73789/125000)), ((450797/1000000),(358153/500000)), ((176127/200000),1), ((46969/250000),(102829/200000)), ((206767/1000000),(560493/1000000)), ((102141/125000),1)]
def cutGroup10 : List Cut := [⟨10,13,true,(102141/125000)⟩, ⟨11,5,false,(171711/200000)⟩, ⟨33,7,true,(126571/1000000)⟩, ⟨12,6,false,(205827/250000)⟩, ⟨34,8,false,(73789/125000)⟩, ⟨34,10,true,(176127/200000)⟩, ⟨35,6,true,(634239/1000000)⟩, ⟨18,7,false,(215297/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((126571/1000000),(539977/1000000)), ((126787/1000000),(362839/1000000)), ((628213/1000000),(172267/200000)), ((298001/500000),(171711/200000)), ((585459/1000000),(172267/200000)), ((298001/500000),(171711/200000)), ((634239/1000000),(205827/250000)), ((126571/1000000),(215297/500000)), ((213277/500000),(73789/125000)), ((450797/1000000),(710657/1000000)), ((176127/200000),1), ((46969/250000),(102829/200000)), ((206767/1000000),(560493/1000000)), ((102141/125000),1)]
def cutGroup11 : List Cut := [⟨19,8,true,(213277/500000)⟩, ⟨21,9,false,(710657/1000000)⟩, ⟨22,3,false,(171711/200000)⟩, ⟨22,5,true,(298001/500000)⟩, ⟨36,4,false,(215387/250000)⟩, ⟨37,0,true,(126571/1000000)⟩, ⟨23,2,false,(172267/200000)⟩, ⟨24,4,false,(172267/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,3,false,(428961/500000)⟩, ⟨26,5,false,(428961/500000)⟩, ⟨27,1,true,(127161/1000000)⟩, ⟨28,4,true,(298001/500000)⟩, ⟨29,9,true,(226051/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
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
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_bounds p hbox hs hstate91


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((13606584507/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-154639536133/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3967935357/20000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4803516067/62500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1640813191/50000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((683793661/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-443364167/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-207679837869/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12625906563/62500000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-34164978181/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-102520331453/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((44200444079/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-15010027373/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13971146131/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((355460927/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((11264459973/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-85121081069/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨789, false, (174790041361/500000000000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨179, false, (79784952519/250000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨149, false, (201999/500000)⟩, ⟨145, false, (201999/500000)⟩, ⟨378, false, (183947500307/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨138, false, (641956819499/1000000000000)⟩, ⟨137, false, (450583497049/1000000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨357, false, (434781/1000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨347, false, (471551437987/1000000000000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨124, false, (428961/500000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨89, false, (172150629813/200000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨14, false, (731351/1000000)⟩, ⟨45, false, (296823592569/500000000000)⟩, ⟨39, false, (411628563609/500000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (82502659771/250000000000)⟩, ⟨469, true, (13971146131/125000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (71039/500000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (300289237229/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27733/200000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (7567607441/50000000000)⟩, ⟨128, true, (94194047889/250000000000)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (29994029037/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (39540858687/250000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨37, true, (154639536133/1000000000000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨34, true, (421473656803/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨27, true, (3815368553/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (7,8,9) true (174790041361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
              [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((174790041361/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,8,9) true (316374883059/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((316374883059/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (79784952519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((79784952519/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (75553120821/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((75553120821/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (201999/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((201999/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (201999/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((201999/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (183947500307/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((183947500307/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (170508141579/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((170508141579/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (641956819499/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((641956819499/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (450583497049/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((450583497049/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (77669624919/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((77669624919/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (434781/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((434781/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (172267/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((172267/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (471551437987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((471551437987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (428961/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((428961/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (199710762771/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((199710762771/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (107235367893/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((107235367893/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (196188757071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((196188757071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (206348416197/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((206348416197/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (428961/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((428961/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (296704413159/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((296704413159/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (367087/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((367087/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (37747189123/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((37747189123/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (367087/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((367087/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (157466006607/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((157466006607/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (172150629813/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((172150629813/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (83689109739/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((83689109739/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (776366160423/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((776366160423/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (731351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((731351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (296823592569/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((296823592569/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (411628563609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((411628563609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (65468625223/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((65468625223/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (172267/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((172267/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32553366263/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32553366263/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (82502659771/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-82502659771/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (13971146131/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13971146131/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (71039/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-71039/500000))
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (300289237229/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-300289237229/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (27733/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-27733/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (7567607441/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-7567607441/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (94194047889/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-94194047889/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (12625906563/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12625906563/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (203295586841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-203295586841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (298001/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-298001/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (29994029037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-29994029037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (39540858687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-39540858687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (154639536133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-154639536133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (610819800853/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-610819800853/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (421473656803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-421473656803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (56991312317/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-56991312317/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (3815368553/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-3815368553/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (186502674211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-186502674211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (186264315391/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-186264315391/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(1,[357, 789]), (-1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 6 7
def clause : Clause := [[(-1,[46, 257]), (-1,[467, 25]), (1,[67, 245]), (-1,[47, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 4 6 7 8 9
def clause : Clause := [[(-1,[678, 349]), (-1,[789, 346]), (1,[689, 347]), (-1,[679, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 0 2 4 7
def clause : Clause := [[(-1,[24, 367]), (1,[247, 36]), (-1,[47, 236]), (-1,[27, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (1,[457, 239]), (-1,[257, 349]), (-1,[247, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 2 5 7 8
def clause : Clause := [[(-1,[257, 389]), (1,[578, 239]), (-1,[278, 359]), (-1,[258, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (-1,[579, 128]), (1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 3 4 6 9
def clause : Clause := [[(-1,[346, 789]), (1,[469, 378]), (-1,[369, 478]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (4,7,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(-1,[257, 139]), (-1,[579, 123]), (1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [[(-1,[23, 147]), (-1,[123, 47]), (1,[13, 247]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 9 3 6 7 8
def clause : Clause := [[(-1,[367, 489]), (-1,[678, 349]), (1,[378, 469]), (-1,[368, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(1,[237, 457]), (-1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 8 9 2 5 1 7
def clause : Clause := [[(-1,[125, 789]), (1,[157, 289]), (-1,[127, 589]), (-1,[257, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,3,7,8)
def clause : Clause := [[(-1,[237]), (1,[278]), (1,[238]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (-1,[127, 378]), (1,[278, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(-1,[235, 137]), (-1,[123, 357]), (1,[237, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [[(-1,[27, 347]), (1,[37, 247]), (-1,[47, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C68.terms (by simpa [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.1
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    signed_clause hs C115.terms (by
      have h := p.upper_area.2
      norm_num [C115.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [31, 82, 53], ⟨36, false, (1351/4000)⟩⟩, ⟨.polynomial 1, [89, 82, 51], ⟨39, true, (340639/1000000)⟩⟩, ⟨.polynomial 2, [79, 72, 61], ⟨235, true, (38247/125000)⟩⟩, ⟨.polynomial 3, [66, 55, 45], ⟨349, true, (297769/1000000)⟩⟩, ⟨.polynomial 4, [94, 89, 93, 90, 33], ⟨37, true, (161717/1000000)⟩⟩, ⟨.polynomial 5, [95, 59, 0, 68, 18], ⟨36, true, (115017/1000000)⟩⟩, ⟨.polynomial 6, [66, 56, 64, 63, 13], ⟨357, true, (47287/500000)⟩⟩, ⟨.polynomial 7, [102, 0, 96, 77, 30], ⟨57, true, (101399/1000000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (101399/1000000)⟩, ⟨357, true, (47287/500000)⟩, ⟨36, true, (115017/1000000)⟩, ⟨37, true, (161717/1000000)⟩, ⟨349, true, (297769/1000000)⟩, ⟨235, true, (38247/125000)⟩, ⟨39, true, (340639/1000000)⟩, ⟨36, false, (1351/4000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 1, 78, 68, 31], ⟨157, true, (32113/250000)⟩⟩, ⟨.polynomial 9, [84, 49, 81, 55, 14], ⟨259, true, (78911/500000)⟩⟩, ⟨.polynomial 10, [75, 50, 70, 56, 15], ⟨359, true, (170173/1000000)⟩⟩, ⟨.polynomial 11, [58, 51, 57, 52, 16], ⟨589, true, (3043/31250)⟩⟩, ⟨.polynomial 12, [106, 76, 99, 91, 31], ⟨13, true, (63333/500000)⟩⟩, ⟨.polynomial 13, [107, 57, 100, 81, 32], ⟨18, true, (152773/1000000)⟩⟩, ⟨.polynomial 14, [76, 51, 65, 59, 23], ⟨478, true, (11517/100000)⟩⟩, ⟨.polynomial 15, [77, 50, 69, 0, 21], ⟨467, true, (49821/500000)⟩⟩]
def state1 : List Endpoint := [⟨467, true, (49821/500000)⟩, ⟨478, true, (11517/100000)⟩, ⟨18, true, (152773/1000000)⟩, ⟨13, true, (63333/500000)⟩, ⟨589, true, (3043/31250)⟩, ⟨359, true, (170173/1000000)⟩, ⟨259, true, (78911/500000)⟩, ⟨157, true, (32113/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 53, 67, 7, 25], ⟨578, true, (99057/1000000)⟩⟩, ⟨.polynomial 17, [68, 55, 67, 0, 17], ⟨357, true, (4023/40000)⟩⟩, ⟨.polynomial 18, [94, 55, 86, 69, 26], ⟨278, true, (177223/1000000)⟩⟩, ⟨.polynomial 19, [16, 105, 1, 115, 89, 109, 48], ⟨237, true, (72759/500000)⟩⟩, ⟨.polynomial 20, [83, 103, 4, 7, 74, 107, 33], ⟨16, true, (100131/1000000)⟩⟩, ⟨.polynomial 21, [85, 103, 65, 15, 82, 0, 29], ⟨46, true, (20629/125000)⟩⟩, ⟨.polynomial 22, [112, 92, 84, 117, 108, 19, 42], ⟨37, true, (100847/500000)⟩⟩, ⟨.polynomial 23, [0, 13, 73, 118, 21, 93, 46], ⟨79, true, (110131/1000000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (110131/1000000)⟩, ⟨37, true, (100847/500000)⟩, ⟨46, true, (20629/125000)⟩, ⟨16, true, (100131/1000000)⟩, ⟨237, true, (72759/500000)⟩, ⟨278, true, (177223/1000000)⟩, ⟨357, true, (4023/40000)⟩, ⟨578, true, (99057/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [111, 94, 69, 119, 110, 96, 44], ⟨17, true, (5467/40000)⟩⟩, ⟨.polynomial 25, [3, 95, 9, 120, 111, 96, 45], ⟨67, true, (20181/200000)⟩⟩, ⟨.polynomial 26, [88, 16, 76, 101, 22, 96, 49], ⟨479, true, (33259/250000)⟩⟩, ⟨.polynomial 27, [64, 24, 78, 99, 83, 97, 44], ⟨137, true, (213877/1000000)⟩⟩, ⟨.polynomial 27, [65, 25, 79, 100, 84, 98, 37], ⟨258, true, (186249/500000)⟩⟩, ⟨.polynomial 28, [1, 19, 79, 101, 84, 99, 52], ⟨179, true, (66411/500000)⟩⟩, ⟨.polynomial 29, [81, 20, 79, 100, 80, 1, 53], ⟨789, true, (71251/500000)⟩⟩, ⟨.polynomial 30, [10, 92, 113, 95, 17, 94, 64], ⟨168, true, (54103/500000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (54103/500000)⟩, ⟨789, true, (71251/500000)⟩, ⟨179, true, (66411/500000)⟩, ⟨258, true, (186249/500000)⟩, ⟨137, true, (213877/1000000)⟩, ⟨479, true, (33259/250000)⟩, ⟨67, true, (20181/200000)⟩, ⟨17, true, (5467/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [67, 28, 1, 95, 66, 93, 45], ⟨689, true, (26293/250000)⟩⟩, ⟨.polynomial 32, [129, 87, 119, 111, 125, 96, 32], ⟨247, true, (2579/25000)⟩⟩, ⟨.polynomial 33, [82, 84, 74, 96, 80, 6, 45], ⟨149, true, (135817/1000000)⟩⟩, ⟨.polynomial 33, [83, 85, 75, 97, 81, 7, 39], ⟨357, true, (73083/500000)⟩⟩, ⟨.polynomial 34, [111, 86, 106, 32, 2, 25, 57], ⟨457, true, (24243/250000)⟩⟩, ⟨.polynomial 35, [107, 86, 18, 26, 8, 87, 58], ⟨578, true, (24721/200000)⟩⟩, ⟨.polynomial 36, [83, 87, 75, 34, 82, 88, 45], ⟨478, true, (11669/100000)⟩⟩, ⟨.polynomial 37, [136, 2, 36, 125, 134, 101, 71], ⟨247, true, (51959/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (51959/500000)⟩, ⟨478, true, (11669/100000)⟩, ⟨578, true, (24721/200000)⟩, ⟨457, true, (24243/250000)⟩, ⟨357, true, (73083/500000)⟩, ⟨149, true, (135817/1000000)⟩, ⟨247, true, (2579/25000)⟩, ⟨689, true, (26293/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, true, (51959/500000)⟩, ⟨478, true, (11669/100000)⟩, ⟨578, true, (24721/200000)⟩, ⟨457, true, (24243/250000)⟩, ⟨357, true, (73083/500000)⟩, ⟨149, true, (135817/1000000)⟩, ⟨689, true, (26293/250000)⟩, ⟨168, true, (54103/500000)⟩, ⟨789, true, (71251/500000)⟩, ⟨179, true, (66411/500000)⟩, ⟨137, true, (213877/1000000)⟩, ⟨479, true, (33259/250000)⟩, ⟨67, true, (20181/200000)⟩, ⟨17, true, (5467/40000)⟩, ⟨79, true, (110131/1000000)⟩, ⟨37, true, (100847/500000)⟩, ⟨237, true, (72759/500000)⟩, ⟨13, true, (63333/500000)⟩, ⟨589, true, (3043/31250)⟩, ⟨359, true, (170173/1000000)⟩, ⟨259, true, (78911/500000)⟩, ⟨57, true, (101399/1000000)⟩, ⟨36, true, (115017/1000000)⟩, ⟨349, true, (297769/1000000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨179, false, (79784952519/250000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨149, false, (201999/500000)⟩, ⟨378, false, (183947500307/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨138, false, (641956819499/1000000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨357, false, (434781/1000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨347, false, (471551437987/1000000000000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨124, false, (428961/500000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨89, false, (172150629813/200000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨14, false, (731351/1000000)⟩, ⟨45, false, (296823592569/500000000000)⟩, ⟨39, false, (411628563609/500000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (300289237229/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27733/200000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (7567607441/50000000000)⟩, ⟨128, true, (94194047889/250000000000)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (39540858687/250000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨34, true, (421473656803/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 27, 28, 29, 30, 32, 34, 36, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 124, 126, 127, 129, 130, 131, 133, 134, 135, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [82, 57, 59, 80, 20, 58, 26], ⟨279, true, (100147/1000000)⟩⟩, ⟨.polynomial 39, [56, 81, 0, 8, 79, 59, 25], ⟨267, true, (11351/100000)⟩⟩, ⟨.polynomial 40, [77, 60, 73, 65, 76, 9, 32], ⟨467, true, (50459/500000)⟩⟩, ⟨.polynomial 41, [79, 93, 96, 73, 20, 65, 57], ⟨168, true, (125663/1000000)⟩⟩, ⟨.polynomial 42, [99, 62, 97, 72, 21, 5, 39], ⟨78, true, (9603/62500)⟩⟩, ⟨.polynomial 43, [94, 63, 90, 73, 93, 6, 40], ⟨278, true, (245579/1000000)⟩⟩, ⟨.polynomial 44, [81, 14, 75, 7, 29, 62, 34], ⟨469, true, (140793/1000000)⟩⟩, ⟨.polynomial 45, [29, 97, 77], ⟨38, true, (301017/1000000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (301017/1000000)⟩, ⟨469, true, (140793/1000000)⟩, ⟨278, true, (245579/1000000)⟩, ⟨78, true, (9603/62500)⟩, ⟨168, true, (125663/1000000)⟩, ⟨467, true, (50459/500000)⟩, ⟨267, true, (11351/100000)⟩, ⟨279, true, (100147/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [23, 22, 75], ⟨39, true, (16193/40000)⟩⟩, ⟨.polynomial 47, [101, 30, 12], ⟨45, true, (291371/1000000)⟩⟩, ⟨.polynomial 48, [102, 23, 74], ⟨14, true, (12907/40000)⟩⟩, ⟨.polynomial 49, [103, 25, 22], ⟨49, true, (336167/1000000)⟩⟩, ⟨.polynomial 50, [7, 26, 20], ⟨89, true, (406281/1000000)⟩⟩, ⟨.polynomial 51, [29, 95, 17], ⟨235, true, (96171/250000)⟩⟩, ⟨.polynomial 52, [30, 13, 81], ⟨239, true, (67733/200000)⟩⟩, ⟨.polynomial 53, [15, 97, 18], ⟨245, true, (29389/100000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (29389/100000)⟩, ⟨239, true, (67733/200000)⟩, ⟨235, true, (96171/250000)⟩, ⟨89, true, (406281/1000000)⟩, ⟨49, true, (336167/1000000)⟩, ⟨14, true, (12907/40000)⟩, ⟨45, true, (291371/1000000)⟩, ⟨39, true, (16193/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [98, 14, 76], ⟨256, true, (29951/100000)⟩⟩, ⟨.polynomial 55, [99, 11, 19], ⟨258, true, (57773/125000)⟩⟩, ⟨.polynomial 56, [12, 17, 26], ⟨289, true, (122057/250000)⟩⟩, ⟨.polynomial 57, [94, 90, 16], ⟨347, true, (143459/500000)⟩⟩, ⟨.polynomial 58, [95, 89, 13], ⟨349, true, (326793/1000000)⟩⟩, ⟨.polynomial 59, [31, 88, 30], ⟨139, true, (439699/1000000)⟩⟩, ⟨.polynomial 60, [92, 91, 28], ⟨389, true, (72793/250000)⟩⟩, ⟨.polynomial 61, [87, 24, 81], ⟨148, true, (30269/100000)⟩⟩]
def state7 : List Endpoint := [⟨148, true, (30269/100000)⟩, ⟨389, true, (72793/250000)⟩, ⟨139, true, (439699/1000000)⟩, ⟨349, true, (326793/1000000)⟩, ⟨347, true, (143459/500000)⟩, ⟨289, true, (122057/250000)⟩, ⟨258, true, (57773/125000)⟩, ⟨256, true, (29951/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [4, 69], ⟨247, true, (110261/1000000)⟩⟩, ⟨.polynomial 63, [14, 75], ⟨15, true, (67713/500000)⟩⟩, ⟨.polynomial 64, [94, 58], ⟨358, true, (160423/1000000)⟩⟩, ⟨.polynomial 65, [7, 63], ⟨357, true, (174893/1000000)⟩⟩, ⟨.polynomial 66, [4, 52], ⟨489, true, (115469/1000000)⟩⟩, ⟨.polynomial 67, [118], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 68, [4], ⟨13, true, (67713/500000)⟩⟩, ⟨.polynomial 69, [107], ⟨145, false, (153/500)⟩⟩]
def state8 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (67713/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (115469/1000000)⟩, ⟨357, true, (174893/1000000)⟩, ⟨358, true, (160423/1000000)⟩, ⟨15, true, (67713/500000)⟩, ⟨247, true, (110261/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [84, 102, 122, 54, 83, 78], ⟨69, false, (140251/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,9, false⟩, [85, 103, 123, 55, 129, 75, 70], ⟨269, false, (663347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [86, 104, 124, 56, 24, 111, 100], ⟨456, true, (34083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 105, 125, 57, 127, 15, 36], ⟨467, true, (26527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [88, 106, 126, 58, 24, 15, 7], ⟨469, true, (192181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [89, 107, 127, 59, 50, 47, 95], ⟨167, true, (61109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [90, 108, 128, 60, 25, 15], ⟨689, true, (123843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [90, 106, 53, 54, 29, 116, 104], ⟨457, true, (121517/1000000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (121517/1000000)⟩, ⟨689, true, (123843/1000000)⟩, ⟨167, true, (61109/500000)⟩, ⟨469, true, (192181/1000000)⟩, ⟨467, true, (26527/200000)⟩, ⟨456, true, (34083/250000)⟩, ⟨269, false, (663347/1000000)⟩, ⟨69, false, (140251/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨457, true, (121517/1000000)⟩, ⟨689, true, (123843/1000000)⟩, ⟨167, true, (61109/500000)⟩, ⟨469, true, (192181/1000000)⟩, ⟨467, true, (26527/200000)⟩, ⟨456, true, (34083/250000)⟩, ⟨269, false, (663347/1000000)⟩, ⟨69, false, (140251/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (67713/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (174893/1000000)⟩, ⟨358, true, (160423/1000000)⟩, ⟨15, true, (67713/500000)⟩, ⟨247, true, (110261/1000000)⟩, ⟨148, true, (30269/100000)⟩, ⟨139, true, (439699/1000000)⟩, ⟨347, true, (143459/500000)⟩, ⟨289, true, (122057/250000)⟩, ⟨258, true, (57773/125000)⟩, ⟨256, true, (29951/100000)⟩, ⟨245, true, (29389/100000)⟩, ⟨239, true, (67733/200000)⟩, ⟨235, true, (96171/250000)⟩, ⟨14, true, (12907/40000)⟩, ⟨45, true, (291371/1000000)⟩, ⟨39, true, (16193/40000)⟩, ⟨38, true, (301017/1000000)⟩, ⟨278, true, (245579/1000000)⟩, ⟨168, true, (125663/1000000)⟩, ⟨279, true, (100147/1000000)⟩, ⟨149, true, (135817/1000000)⟩, ⟨137, true, (213877/1000000)⟩, ⟨479, true, (33259/250000)⟩, ⟨67, true, (20181/200000)⟩, ⟨17, true, (5467/40000)⟩, ⟨79, true, (110131/1000000)⟩, ⟨37, true, (100847/500000)⟩, ⟨589, true, (3043/31250)⟩, ⟨359, true, (170173/1000000)⟩, ⟨259, true, (78911/500000)⟩, ⟨57, true, (101399/1000000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨179, false, (79784952519/250000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨149, false, (201999/500000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨138, false, (641956819499/1000000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨347, false, (471551437987/1000000000000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨124, false, (428961/500000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨14, false, (731351/1000000)⟩, ⟨45, false, (296823592569/500000000000)⟩, ⟨39, false, (411628563609/500000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (300289237229/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27733/200000)⟩, ⟨129, true, (7567607441/50000000000)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨34, true, (421473656803/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 34, 36, 39, 45, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [65, 0, 41, 98, 106, 95, 23], ⟨237, true, (5327/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [66, 1, 42, 99, 103, 92, 21], ⟨267, true, (125351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [66, 77, 37, 100, 98, 76, 31], ⟨678, true, (97153/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 73, 39, 37, 28, 8, 79], ⟨457, true, (126113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [64, 15, 93, 3, 108, 103], ⟨57, true, (60901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [65, 16, 94, 4, 106, 31, 102], ⟨79, true, (68749/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [66, 17, 95, 5, 101, 63], ⟨247, false, (170769/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [67, 18, 96, 6, 66, 55], ⟨378, false, (67313/200000)⟩⟩]
def state10 : List Endpoint := [⟨378, false, (67313/200000)⟩, ⟨247, false, (170769/500000)⟩, ⟨79, true, (68749/500000)⟩, ⟨57, true, (60901/500000)⟩, ⟨457, true, (126113/1000000)⟩, ⟨678, true, (97153/1000000)⟩, ⟨267, true, (125351/1000000)⟩, ⟨237, true, (5327/31250)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [68, 19, 97, 7, 98, 90], ⟨157, true, (86467/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [69, 20, 98, 8, 96, 25, 82], ⟨179, true, (150817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [68, 88, 40, 9, 29, 22, 48], ⟨578, true, (152187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [68, 7, 100, 25, 114, 35, 24], ⟨17, true, (68439/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,9, true⟩, [66, 1, 40, 101, 52, 30], ⟨279, true, (107247/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [67, 2, 41, 102, 73, 25], ⟨357, false, (398407/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [20, 84, 1, 12, 35, 19, 90], ⟨457, true, (12817/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [66, 90, 47, 32, 121, 120, 118], ⟨27, true, (93/800)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (93/800)⟩, ⟨457, true, (12817/100000)⟩, ⟨357, false, (398407/1000000)⟩, ⟨279, true, (107247/1000000)⟩, ⟨17, true, (68439/500000)⟩, ⟨578, true, (152187/1000000)⟩, ⟨179, true, (150817/1000000)⟩, ⟨157, true, (86467/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [67, 91, 48, 33, 68, 24], ⟨457, false, (67151/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [68, 92, 49, 34, 68], ⟨147, false, (357127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [69, 93, 50, 35, 57, 94, 91], ⟨579, true, (20273/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [69, 23, 100, 103, 104, 51], ⟨136, true, (44763/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [70, 24, 101, 104, 72, 3], ⟨456, false, (4607/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [71, 25, 102, 105, 72, 3], ⟨146, false, (117991/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, false⟩, [72, 26, 103, 106, 68, 67, 65], ⟨169, false, (555629/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [72, 14, 55, 34, 106, 100, 38], ⟨478, true, (135577/1000000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (135577/1000000)⟩, ⟨169, false, (555629/1000000)⟩, ⟨146, false, (117991/200000)⟩, ⟨456, false, (4607/15625)⟩, ⟨136, true, (44763/250000)⟩, ⟨579, true, (20273/200000)⟩, ⟨147, false, (357127/1000000)⟩, ⟨457, false, (67151/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨478, true, (135577/1000000)⟩, ⟨169, false, (555629/1000000)⟩, ⟨146, false, (117991/200000)⟩, ⟨456, false, (4607/15625)⟩, ⟨136, true, (44763/250000)⟩, ⟨579, true, (20273/200000)⟩, ⟨27, true, (93/800)⟩, ⟨457, true, (12817/100000)⟩, ⟨357, false, (398407/1000000)⟩, ⟨279, true, (107247/1000000)⟩, ⟨17, true, (68439/500000)⟩, ⟨578, true, (152187/1000000)⟩, ⟨179, true, (150817/1000000)⟩, ⟨157, true, (86467/500000)⟩, ⟨378, false, (67313/200000)⟩, ⟨247, false, (170769/500000)⟩, ⟨79, true, (68749/500000)⟩, ⟨57, true, (60901/500000)⟩, ⟨678, true, (97153/1000000)⟩, ⟨689, true, (123843/1000000)⟩, ⟨167, true, (61109/500000)⟩, ⟨469, true, (192181/1000000)⟩, ⟨467, true, (26527/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (67713/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (174893/1000000)⟩, ⟨15, true, (67713/500000)⟩, ⟨247, true, (110261/1000000)⟩, ⟨239, true, (67733/200000)⟩, ⟨38, true, (301017/1000000)⟩, ⟨278, true, (245579/1000000)⟩, ⟨168, true, (125663/1000000)⟩, ⟨149, true, (135817/1000000)⟩, ⟨137, true, (213877/1000000)⟩, ⟨479, true, (33259/250000)⟩, ⟨37, true, (100847/500000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨149, false, (201999/500000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨138, false, (641956819499/1000000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨124, false, (428961/500000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨45, false, (296823592569/500000000000)⟩, ⟨39, false, (411628563609/500000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (300289237229/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (27733/200000)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨34, true, (421473656803/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27, 28, 32, 33, 34, 35, 37, 38, 46, 51, 52, 53, 55, 56, 57, 61, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 127, 128, 129, 130] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [14, 18, 72, 73, 36, 30], ⟨36, true, (138909/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,8, false⟩, [15, 19, 73, 74, 42, 64], ⟨168, false, (261487/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [4, 22, 24, 69, 25, 5], ⟨457, false, (4817/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 66, 14, 16, 92, 27, 33], ⟨37, true, (46369/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [5, 66, 16, 24, 29, 89, 33], ⟨237, true, (178169/1000000)⟩⟩, ⟨.polynomial 0, [4, 92, 77], ⟨38, true, (324909/1000000)⟩⟩, ⟨.polynomial 1, [2, 22, 76], ⟨39, true, (462343/1000000)⟩⟩, ⟨.polynomial 70, [95, 24, 14], ⟨45, true, (85743/250000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (85743/250000)⟩, ⟨39, true, (462343/1000000)⟩, ⟨38, true, (324909/1000000)⟩, ⟨237, true, (178169/1000000)⟩, ⟨37, true, (46369/200000)⟩, ⟨457, false, (4817/20000)⟩, ⟨168, false, (261487/1000000)⟩, ⟨36, true, (138909/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [96, 18, 75], ⟨14, true, (161439/500000)⟩⟩, ⟨.polynomial 72, [97, 25, 44], ⟨49, true, (181767/500000)⟩⟩, ⟨.polynomial 2, [5, 90, 36], ⟨235, true, (223031/500000)⟩⟩, ⟨.polynomial 73, [6, 20, 81], ⟨239, true, (23651/62500)⟩⟩, ⟨.polynomial 74, [40, 92, 19], ⟨245, true, (331431/1000000)⟩⟩, ⟨.polynomial 75, [93, 44, 24], ⟨258, true, (245383/500000)⟩⟩, ⟨.polynomial 76, [58, 90, 18], ⟨146, false, (58587/100000)⟩⟩, ⟨.polynomial 77, [91, 88, 37], ⟨347, true, (63727/200000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (63727/200000)⟩, ⟨146, false, (58587/100000)⟩, ⟨258, true, (245383/500000)⟩, ⟨245, true, (331431/1000000)⟩, ⟨239, true, (23651/62500)⟩, ⟨235, true, (223031/500000)⟩, ⟨49, true, (181767/500000)⟩, ⟨14, true, (161439/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [92, 87, 37], ⟨349, true, (378181/1000000)⟩⟩, ⟨.polynomial 78, [21, 89, 49], ⟨138, true, (79543/200000)⟩⟩, ⟨.polynomial 79, [52, 88, 30], ⟨139, true, (228847/500000)⟩⟩, ⟨.polynomial 80, [92, 91, 37], ⟨378, true, (283153/1000000)⟩⟩, ⟨.polynomial 81, [92, 91, 39], ⟨389, true, (309843/1000000)⟩⟩, ⟨.polynomial 82, [88, 21, 84], ⟨148, true, (321577/1000000)⟩⟩, ⟨.polynomial 83, [35, 86, 42], ⟨156, true, (48519/125000)⟩⟩, ⟨.polynomial 84, [36, 34, 86], ⟨158, true, (418121/1000000)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (418121/1000000)⟩, ⟨156, true, (48519/125000)⟩, ⟨148, true, (321577/1000000)⟩, ⟨389, true, (309843/1000000)⟩, ⟨378, true, (283153/1000000)⟩, ⟨139, true, (228847/500000)⟩, ⟨138, true, (79543/200000)⟩, ⟨349, true, (378181/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [20, 96, 18, 97, 38], ⟨36, true, (76921/500000)⟩⟩, ⟨.polynomial 86, [94, 58, 93, 3, 48], ⟨489, true, (139011/1000000)⟩⟩, ⟨.polynomial 87, [18, 91, 53, 94, 49], ⟨59, true, (29079/200000)⟩⟩, ⟨.polynomial 9, [14, 92, 108, 95, 50], ⟨259, true, (2243/10000)⟩⟩, ⟨.polynomial 10, [106, 93, 102, 96, 51], ⟨359, true, (7021/31250)⟩⟩, ⟨.polynomial 11, [98, 94, 97, 5, 52], ⟨589, true, (7767/50000)⟩⟩, ⟨.polynomial 12, [122, 107, 21, 55, 79], ⟨13, true, (180231/1000000)⟩⟩, ⟨.polynomial 88, [0, 9, 22, 13, 75], ⟨18, true, (54309/250000)⟩⟩]
def state16 : List Endpoint := [⟨18, true, (54309/250000)⟩, ⟨13, true, (180231/1000000)⟩, ⟨589, true, (7767/50000)⟩, ⟨359, true, (7021/31250)⟩, ⟨259, true, (2243/10000)⟩, ⟨59, true, (29079/200000)⟩, ⟨489, true, (139011/1000000)⟩, ⟨36, true, (76921/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨18, true, (54309/250000)⟩, ⟨589, true, (7767/50000)⟩, ⟨359, true, (7021/31250)⟩, ⟨259, true, (2243/10000)⟩, ⟨59, true, (29079/200000)⟩, ⟨489, true, (139011/1000000)⟩, ⟨36, true, (76921/500000)⟩, ⟨156, true, (48519/125000)⟩, ⟨148, true, (321577/1000000)⟩, ⟨389, true, (309843/1000000)⟩, ⟨378, true, (283153/1000000)⟩, ⟨139, true, (228847/500000)⟩, ⟨138, true, (79543/200000)⟩, ⟨349, true, (378181/1000000)⟩, ⟨347, true, (63727/200000)⟩, ⟨146, false, (58587/100000)⟩, ⟨258, true, (245383/500000)⟩, ⟨245, true, (331431/1000000)⟩, ⟨239, true, (23651/62500)⟩, ⟨235, true, (223031/500000)⟩, ⟨49, true, (181767/500000)⟩, ⟨14, true, (161439/500000)⟩, ⟨39, true, (462343/1000000)⟩, ⟨38, true, (324909/1000000)⟩, ⟨457, false, (4817/20000)⟩, ⟨168, false, (261487/1000000)⟩, ⟨136, true, (44763/250000)⟩, ⟨579, true, (20273/200000)⟩, ⟨27, true, (93/800)⟩, ⟨457, true, (12817/100000)⟩, ⟨357, false, (398407/1000000)⟩, ⟨157, true, (86467/500000)⟩, ⟨378, false, (67313/200000)⟩, ⟨247, false, (170769/500000)⟩, ⟨678, true, (97153/1000000)⟩, ⟨167, true, (61109/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨278, true, (245579/1000000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨149, false, (201999/500000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨138, false, (641956819499/1000000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨45, false, (296823592569/500000000000)⟩, ⟨39, false, (411628563609/500000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (300289237229/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨34, true, (421473656803/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 30, 36, 37, 38, 39, 40, 45, 46, 47, 50, 52, 55, 57, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [37, 8, 82, 12, 46], ⟨128, true, (47609/125000)⟩⟩, ⟨.polynomial 90, [24, 9, 1, 76, 44], ⟨48, true, (48557/250000)⟩⟩, ⟨.polynomial 22, [90, 81, 16, 93, 88, 21, 53], ⟨37, true, (47221/200000)⟩⟩, ⟨.polynomial 23, [0, 6, 73, 94, 25, 82, 57], ⟨79, true, (38581/250000)⟩⟩, ⟨.polynomial 24, [25, 83, 71, 95, 90, 84, 55], ⟨17, true, (2243/15625)⟩⟩, ⟨.polynomial 26, [19, 8, 75, 22, 18, 84, 59], ⟨479, true, (37447/200000)⟩⟩, ⟨.polynomial 27, [70, 25, 16, 86, 18, 85, 55], ⟨137, true, (246699/1000000)⟩⟩, ⟨.polynomial 28, [0, 10, 77, 87, 18, 86, 61], ⟨179, true, (184851/1000000)⟩⟩]
def state17 : List Endpoint := [⟨179, true, (184851/1000000)⟩, ⟨137, true, (246699/1000000)⟩, ⟨479, true, (37447/200000)⟩, ⟨17, true, (2243/15625)⟩, ⟨79, true, (38581/250000)⟩, ⟨37, true, (47221/200000)⟩, ⟨48, true, (48557/250000)⟩, ⟨128, true, (47609/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [18, 11, 17, 87, 78, 24, 62], ⟨789, true, (93961/500000)⟩⟩, ⟨.polynomial 91, [88, 20, 36, 46, 12, 2, 54], ⟨279, true, (73247/500000)⟩⟩, ⟨.polynomial 92, [76, 7, 95, 24, 8, 83, 42], ⟨46, true, (41391/200000)⟩⟩, ⟨.polynomial 93, [103, 81, 97, 29, 39, 24, 70], ⟨247, true, (117191/1000000)⟩⟩, ⟨.polynomial 34, [29, 82, 91, 25, 0, 14, 36], ⟨239, true, (383323/1000000)⟩⟩, ⟨.polynomial 35, [92, 22, 51, 15, 29, 83, 65], ⟨578, true, (176567/1000000)⟩⟩, ⟨.polynomial 36, [81, 23, 78, 27, 22, 84, 56], ⟨478, true, (68833/500000)⟩⟩, ⟨.polynomial 94, [22, 85, 50, 17, 46, 86, 57], ⟨567, true, (3649/31250)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (3649/31250)⟩, ⟨478, true, (68833/500000)⟩, ⟨578, true, (176567/1000000)⟩, ⟨239, true, (383323/1000000)⟩, ⟨247, true, (117191/1000000)⟩, ⟨46, true, (41391/200000)⟩, ⟨279, true, (73247/500000)⟩, ⟨789, true, (93961/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [109, 45, 35, 102, 107, 30, 77], ⟨247, true, (65497/500000)⟩⟩, ⟨.polynomial 95, [110, 84, 54, 103, 107, 31, 50], ⟨13, true, (94029/500000)⟩⟩, ⟨.polynomial 96, [91, 23, 52, 31, 90, 12, 50], ⟨469, true, (99657/500000)⟩⟩, ⟨.polynomial 97, [89, 18, 9, 31, 6, 83, 58], ⟨237, true, (102199/500000)⟩⟩, ⟨.polynomial 41, [97, 105, 41, 92, 2, 86, 45], ⟨34, true, (85709/200000)⟩⟩, ⟨.polynomial 41, [98, 106, 42, 93, 3, 87, 83], ⟨168, true, (34423/250000)⟩⟩, ⟨.polynomial 98, [35, 107, 42, 94, 44, 88, 84], ⟨689, true, (17199/125000)⟩⟩, ⟨.polynomial 42, [2, 87, 44, 33, 5, 8, 69], ⟨78, true, (36639/200000)⟩⟩]
def state19 : List Endpoint := [⟨78, true, (36639/200000)⟩, ⟨689, true, (17199/125000)⟩, ⟨168, true, (34423/250000)⟩, ⟨34, true, (85709/200000)⟩, ⟨237, true, (102199/500000)⟩, ⟨469, true, (99657/500000)⟩, ⟨13, true, (94029/500000)⟩, ⟨247, true, (65497/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [108, 88, 106, 34, 61, 9, 70], ⟨278, true, (271721/1000000)⟩⟩, ⟨.polynomial 45, [31, 110, 97], ⟨38, true, (169921/500000)⟩⟩, ⟨.polynomial 48, [112, 21, 93], ⟨14, true, (20597/62500)⟩⟩, ⟨.polynomial 49, [113, 23, 21], ⟨49, true, (434559/1000000)⟩⟩, ⟨.polynomial 50, [4, 24, 19], ⟨89, true, (525441/1000000)⟩⟩, ⟨.polynomial 52, [9, 19, 99], ⟨239, true, (110973/250000)⟩⟩, ⟨.polynomial 53, [13, 109, 59], ⟨245, true, (88041/250000)⟩⟩, ⟨.polynomial 55, [110, 6, 17], ⟨258, true, (67661/125000)⟩⟩]
def state20 : List Endpoint := [⟨258, true, (67661/125000)⟩, ⟨245, true, (88041/250000)⟩, ⟨239, true, (110973/250000)⟩, ⟨89, true, (525441/1000000)⟩, ⟨49, true, (434559/1000000)⟩, ⟨14, true, (20597/62500)⟩, ⟨38, true, (169921/500000)⟩, ⟨278, true, (271721/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨258, true, (67661/125000)⟩, ⟨245, true, (88041/250000)⟩, ⟨239, true, (110973/250000)⟩, ⟨89, true, (525441/1000000)⟩, ⟨49, true, (434559/1000000)⟩, ⟨14, true, (20597/62500)⟩, ⟨38, true, (169921/500000)⟩, ⟨278, true, (271721/1000000)⟩, ⟨689, true, (17199/125000)⟩, ⟨168, true, (34423/250000)⟩, ⟨237, true, (102199/500000)⟩, ⟨469, true, (99657/500000)⟩, ⟨13, true, (94029/500000)⟩, ⟨247, true, (65497/500000)⟩, ⟨567, true, (3649/31250)⟩, ⟨478, true, (68833/500000)⟩, ⟨46, true, (41391/200000)⟩, ⟨279, true, (73247/500000)⟩, ⟨789, true, (93961/500000)⟩, ⟨179, true, (184851/1000000)⟩, ⟨137, true, (246699/1000000)⟩, ⟨479, true, (37447/200000)⟩, ⟨17, true, (2243/15625)⟩, ⟨79, true, (38581/250000)⟩, ⟨37, true, (47221/200000)⟩, ⟨589, true, (7767/50000)⟩, ⟨359, true, (7021/31250)⟩, ⟨259, true, (2243/10000)⟩, ⟨59, true, (29079/200000)⟩, ⟨489, true, (139011/1000000)⟩, ⟨36, true, (76921/500000)⟩, ⟨378, true, (283153/1000000)⟩, ⟨347, true, (63727/200000)⟩, ⟨146, false, (58587/100000)⟩, ⟨457, false, (4817/20000)⟩, ⟨136, true, (44763/250000)⟩, ⟨357, false, (398407/1000000)⟩, ⟨167, true, (61109/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨149, false, (201999/500000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨45, false, (296823592569/500000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (300289237229/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 42, 46, 47, 56, 58, 62, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [7, 17, 18], ⟨289, true, (606137/1000000)⟩⟩, ⟨.polynomial 99, [47, 33, 21], ⟨147, false, (73147/250000)⟩⟩, ⟨.polynomial 58, [77, 72, 13], ⟨349, true, (192657/500000)⟩⟩, ⟨.polynomial 59, [23, 72, 22], ⟨139, true, (10491/20000)⟩⟩, ⟨.polynomial 60, [75, 74, 12], ⟨389, true, (40449/125000)⟩⟩, ⟨.polynomial 61, [71, 20, 68], ⟨148, true, (161833/500000)⟩⟩, ⟨.polynomial 100, [43, 25, 68], ⟨169, true, (400069/1000000)⟩⟩, ⟨.polynomial 101, [70, 26, 25], ⟨189, true, (465773/1000000)⟩⟩]
def state21 : List Endpoint := [⟨189, true, (465773/1000000)⟩, ⟨169, true, (400069/1000000)⟩, ⟨148, true, (161833/500000)⟩, ⟨389, true, (40449/125000)⟩, ⟨139, true, (10491/20000)⟩, ⟨349, true, (192657/500000)⟩, ⟨147, false, (73147/250000)⟩, ⟨289, true, (606137/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [13, 66], ⟨15, true, (17289/125000)⟩⟩, ⟨.polynomial 64, [40, 45], ⟨358, true, (172879/1000000)⟩⟩, ⟨.polynomial 65, [42, 57], ⟨357, true, (97113/500000)⟩⟩, ⟨.polynomial 102, [4, 44], ⟨149, true, (3419/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 83, 96, 42, 17, 88, 6], ⟨146, true, (390469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 84, 97, 43, 98, 45, 28], ⟨467, true, (18273/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 85, 98, 44, 18, 11, 43], ⟨469, true, (9409/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 86, 99, 45, 37, 35, 78], ⟨167, true, (32317/250000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (32317/250000)⟩, ⟨469, true, (9409/40000)⟩, ⟨467, true, (18273/125000)⟩, ⟨146, true, (390469/1000000)⟩, ⟨149, true, (3419/20000)⟩, ⟨357, true, (97113/500000)⟩, ⟨358, true, (172879/1000000)⟩, ⟨15, true, (17289/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [75, 87, 100, 46, 19, 11], ⟨689, true, (150759/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [74, 38, 40, 102, 101, 82, 0], ⟨678, true, (49959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [72, 7, 96, 28, 107, 104], ⟨57, true, (126713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [73, 8, 97, 29, 102, 70], ⟨247, false, (40739/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [74, 9, 98, 30, 73, 64], ⟨378, false, (168139/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [75, 10, 99, 31, 100, 94], ⟨157, true, (4591/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [74, 91, 39, 32, 22, 12, 47], ⟨578, true, (12983/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [72, 0, 30, 101, 110, 51, 26], ⟨79, true, (8681/50000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (8681/50000)⟩, ⟨578, true, (12983/62500)⟩, ⟨157, true, (4591/25000)⟩, ⟨378, false, (168139/500000)⟩, ⟨247, false, (40739/125000)⟩, ⟨57, true, (126713/1000000)⟩, ⟨678, true, (49959/500000)⟩, ⟨689, true, (150759/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,9, true⟩, [73, 1, 31, 102, 51, 23], ⟨279, true, (18687/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [74, 2, 32, 103, 80, 72, 99], ⟨347, false, (464409/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [75, 3, 33, 104, 80, 16], ⟨357, false, (186237/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [75, 45, 2, 34, 28, 95, 94], ⟨457, true, (14977/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [74, 15, 63, 103, 71, 70], ⟨169, false, (550073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [75, 95, 49, 61, 55, 96, 93], ⟨579, true, (107273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [4, 16, 102, 105, 113, 40], ⟨236, true, (48401/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [5, 17, 103, 106, 107, 51], ⟨136, true, (188379/1000000)⟩⟩]
def state24 : List Endpoint := [⟨136, true, (188379/1000000)⟩, ⟨236, true, (48401/500000)⟩, ⟨579, true, (107273/1000000)⟩, ⟨169, false, (550073/1000000)⟩, ⟨457, true, (14977/100000)⟩, ⟨357, false, (186237/500000)⟩, ⟨347, false, (464409/1000000)⟩, ⟨279, true, (18687/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨136, true, (188379/1000000)⟩, ⟨236, true, (48401/500000)⟩, ⟨579, true, (107273/1000000)⟩, ⟨169, false, (550073/1000000)⟩, ⟨457, true, (14977/100000)⟩, ⟨357, false, (186237/500000)⟩, ⟨347, false, (464409/1000000)⟩, ⟨79, true, (8681/50000)⟩, ⟨578, true, (12983/62500)⟩, ⟨157, true, (4591/25000)⟩, ⟨378, false, (168139/500000)⟩, ⟨247, false, (40739/125000)⟩, ⟨57, true, (126713/1000000)⟩, ⟨678, true, (49959/500000)⟩, ⟨689, true, (150759/1000000)⟩, ⟨167, true, (32317/250000)⟩, ⟨469, true, (9409/40000)⟩, ⟨467, true, (18273/125000)⟩, ⟨149, true, (3419/20000)⟩, ⟨357, true, (97113/500000)⟩, ⟨358, true, (172879/1000000)⟩, ⟨15, true, (17289/125000)⟩, ⟨189, true, (465773/1000000)⟩, ⟨148, true, (161833/500000)⟩, ⟨139, true, (10491/20000)⟩, ⟨147, false, (73147/250000)⟩, ⟨239, true, (110973/250000)⟩, ⟨14, true, (20597/62500)⟩, ⟨38, true, (169921/500000)⟩, ⟨278, true, (271721/1000000)⟩, ⟨168, true, (34423/250000)⟩, ⟨13, true, (94029/500000)⟩, ⟨247, true, (65497/500000)⟩, ⟨567, true, (3649/31250)⟩, ⟨46, true, (41391/200000)⟩, ⟨179, true, (184851/1000000)⟩, ⟨137, true, (246699/1000000)⟩, ⟨37, true, (47221/200000)⟩, ⟨457, false, (4817/20000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨158, false, (75553120821/100000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨58, false, (83689109739/100000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (610819800853/1000000000000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 28, 30, 34, 37, 38, 39, 41, 44, 45, 46, 48, 51, 52, 56, 66, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [6, 17, 71, 73, 47, 38], ⟨456, false, (287681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [7, 18, 72, 74, 47, 26], ⟨146, false, (572909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 11, 38, 21, 74, 69, 25], ⟨478, true, (145013/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [13, 16, 73, 74, 40, 31], ⟨36, true, (79641/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [2, 19, 21, 69, 43, 3], ⟨457, false, (233983/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 67, 13, 14, 88, 36, 33], ⟨37, true, (276989/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [9, 67, 41, 21, 46, 7, 32], ⟨237, true, (52293/250000)⟩⟩, ⟨.polynomial 103, [3, 41, 80], ⟨34, true, (459237/1000000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (459237/1000000)⟩, ⟨237, true, (52293/250000)⟩, ⟨37, true, (276989/1000000)⟩, ⟨457, false, (233983/1000000)⟩, ⟨36, true, (79641/500000)⟩, ⟨478, true, (145013/1000000)⟩, ⟨146, false, (572909/1000000)⟩, ⟨456, false, (287681/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [4, 89, 78], ⟨38, true, (172641/500000)⟩⟩, ⟨.polynomial 1, [3, 16, 77], ⟨39, true, (543609/1000000)⟩⟩, ⟨.polynomial 70, [92, 22, 14], ⟨45, true, (369483/1000000)⟩⟩, ⟨.polynomial 104, [12, 89, 84], ⟨234, true, (141401/500000)⟩⟩, ⟨.polynomial 2, [5, 88, 31], ⟨235, true, (248199/500000)⟩⟩, ⟨.polynomial 74, [45, 89, 17], ⟨245, true, (93441/250000)⟩⟩, ⟨.polynomial 75, [90, 43, 22], ⟨258, true, (572449/1000000)⟩⟩, ⟨.polynomial 77, [88, 86, 32], ⟨347, true, (41523/125000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (41523/125000)⟩, ⟨258, true, (572449/1000000)⟩, ⟨245, true, (93441/250000)⟩, ⟨235, true, (248199/500000)⟩, ⟨234, true, (141401/500000)⟩, ⟨45, true, (369483/1000000)⟩, ⟨39, true, (543609/1000000)⟩, ⟨38, true, (172641/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 3, [89, 85, 32], ⟨349, true, (16849/40000)⟩⟩, ⟨.polynomial 105, [36, 53, 26], ⟨135, true, (124913/200000)⟩⟩, ⟨.polynomial 78, [18, 88, 48], ⟨138, true, (419071/1000000)⟩⟩, ⟨.polynomial 80, [90, 89, 32], ⟨378, true, (142959/500000)⟩⟩, ⟨.polynomial 81, [90, 89, 34], ⟨389, true, (336759/1000000)⟩⟩, ⟨.polynomial 82, [86, 18, 83], ⟨148, true, (331013/1000000)⟩⟩, ⟨.polynomial 83, [31, 55, 37], ⟨156, true, (107419/250000)⟩⟩, ⟨.polynomial 84, [32, 31, 85], ⟨158, true, (30273/62500)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (30273/62500)⟩, ⟨156, true, (107419/250000)⟩, ⟨148, true, (331013/1000000)⟩, ⟨389, true, (336759/1000000)⟩, ⟨378, true, (142959/500000)⟩, ⟨138, true, (419071/1000000)⟩, ⟨135, true, (124913/200000)⟩, ⟨349, true, (16849/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 106, [39, 59, 85], ⟨169, true, (407119/1000000)⟩⟩, ⟨.polynomial 85, [19, 95, 16, 96, 35], ⟨36, true, (172093/1000000)⟩⟩, ⟨.polynomial 107, [14, 97, 19, 99, 32], ⟨236, true, (2463/25000)⟩⟩, ⟨.polynomial 108, [13, 45, 106, 93, 77], ⟨145, true, (28913/200000)⟩⟩, ⟨.polynomial 86, [95, 46, 94, 6, 67], ⟨489, true, (152557/1000000)⟩⟩, ⟨.polynomial 109, [112, 96, 18, 49, 85], ⟨345, true, (72101/500000)⟩⟩, ⟨.polynomial 87, [19, 93, 51, 96, 69], ⟨59, true, (154329/1000000)⟩⟩, ⟨.polynomial 8, [108, 50, 107, 13, 85], ⟨157, true, (186679/1000000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (186679/1000000)⟩, ⟨59, true, (154329/1000000)⟩, ⟨345, true, (72101/500000)⟩, ⟨489, true, (152557/1000000)⟩, ⟨145, true, (28913/200000)⟩, ⟨236, true, (2463/25000)⟩, ⟨36, true, (172093/1000000)⟩, ⟨169, true, (407119/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨157, true, (186679/1000000)⟩, ⟨59, true, (154329/1000000)⟩, ⟨345, true, (72101/500000)⟩, ⟨489, true, (152557/1000000)⟩, ⟨145, true, (28913/200000)⟩, ⟨236, true, (2463/25000)⟩, ⟨36, true, (172093/1000000)⟩, ⟨169, true, (407119/1000000)⟩, ⟨158, true, (30273/62500)⟩, ⟨156, true, (107419/250000)⟩, ⟨148, true, (331013/1000000)⟩, ⟨389, true, (336759/1000000)⟩, ⟨378, true, (142959/500000)⟩, ⟨138, true, (419071/1000000)⟩, ⟨135, true, (124913/200000)⟩, ⟨349, true, (16849/40000)⟩, ⟨347, true, (41523/125000)⟩, ⟨258, true, (572449/1000000)⟩, ⟨245, true, (93441/250000)⟩, ⟨235, true, (248199/500000)⟩, ⟨234, true, (141401/500000)⟩, ⟨39, true, (543609/1000000)⟩, ⟨34, true, (459237/1000000)⟩, ⟨37, true, (276989/1000000)⟩, ⟨457, false, (233983/1000000)⟩, ⟨146, false, (572909/1000000)⟩, ⟨579, true, (107273/1000000)⟩, ⟨457, true, (14977/100000)⟩, ⟨357, false, (186237/500000)⟩, ⟨578, true, (12983/62500)⟩, ⟨247, false, (40739/125000)⟩, ⟨167, true, (32317/250000)⟩, ⟨357, true, (97113/500000)⟩, ⟨189, true, (465773/1000000)⟩, ⟨139, true, (10491/20000)⟩, ⟨14, true, (20597/62500)⟩, ⟨168, true, (34423/250000)⟩, ⟨247, true, (65497/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨135, false, (172267/200000)⟩, ⟨134, false, (428961/500000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (12625906563/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 30, 34, 36, 37, 40, 43, 47, 51, 54, 56, 59, 62, 64, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 9, [18, 60, 74, 63, 38], ⟨259, true, (118583/500000)⟩⟩, ⟨.polynomial 10, [3, 61, 15, 64, 39], ⟨359, true, (58411/250000)⟩⟩, ⟨.polynomial 11, [66, 62, 65, 10, 40], ⟨589, true, (87737/500000)⟩⟩, ⟨.polynomial 110, [40, 35, 76, 19, 27], ⟨237, true, (240767/1000000)⟩⟩, ⟨.polynomial 23, [27, 3, 69, 86, 25, 77, 56], ⟨79, true, (181963/1000000)⟩⟩, ⟨.polynomial 24, [40, 78, 67, 87, 84, 79, 54], ⟨17, true, (72299/500000)⟩⟩, ⟨.polynomial 26, [22, 5, 71, 24, 21, 79, 58], ⟨479, true, (208011/1000000)⟩⟩, ⟨.polynomial 27, [66, 26, 19, 81, 20, 80, 54], ⟨137, true, (64157/250000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (64157/250000)⟩, ⟨479, true, (208011/1000000)⟩, ⟨17, true, (72299/500000)⟩, ⟨79, true, (181963/1000000)⟩, ⟨237, true, (240767/1000000)⟩, ⟨589, true, (87737/500000)⟩, ⟨359, true, (58411/250000)⟩, ⟨259, true, (118583/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 28, [0, 7, 73, 82, 42, 81, 60], ⟨179, true, (4017/20000)⟩⟩, ⟨.polynomial 29, [21, 8, 20, 82, 74, 26, 61], ⟨789, true, (103767/500000)⟩⟩, ⟨.polynomial 111, [46, 25, 43, 80, 17, 79, 54], ⟨689, true, (162227/1000000)⟩⟩, ⟨.polynomial 91, [84, 45, 37, 50, 10, 3, 54], ⟨279, true, (32409/200000)⟩⟩, ⟨.polynomial 36, [74, 23, 71, 27, 22, 77, 53], ⟨478, true, (37123/250000)⟩⟩, ⟨.polynomial 94, [22, 78, 44, 11, 13, 79, 54], ⟨567, true, (128327/1000000)⟩⟩, ⟨.polynomial 37, [98, 41, 33, 93, 96, 30, 70], ⟨247, true, (70847/500000)⟩⟩, ⟨.polynomial 95, [99, 77, 54, 94, 96, 31, 45], ⟨13, true, (200941/1000000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (200941/1000000)⟩, ⟨247, true, (70847/500000)⟩, ⟨567, true, (128327/1000000)⟩, ⟨478, true, (37123/250000)⟩, ⟨279, true, (32409/200000)⟩, ⟨689, true, (162227/1000000)⟩, ⟨789, true, (103767/500000)⟩, ⟨179, true, (4017/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 41, [87, 94, 51, 83, 0, 77, 73], ⟨168, true, (139927/1000000)⟩⟩, ⟨.polynomial 42, [39, 76, 52, 29, 1, 4, 61], ⟨78, true, (19439/100000)⟩⟩, ⟨.polynomial 43, [38, 77, 94, 30, 57, 5, 62], ⟨278, true, (138787/500000)⟩⟩, ⟨.polynomial 112, [93, 9, 91, 16, 92, 52, 65], ⟨157, true, (190173/1000000)⟩⟩, ⟨.polynomial 45, [26, 98, 87], ⟨38, true, (358093/1000000)⟩⟩, ⟨.polynomial 46, [44, 16, 86], ⟨39, true, (34497/62500)⟩⟩, ⟨.polynomial 48, [101, 16, 84], ⟨14, true, (165299/500000)⟩⟩, ⟨.polynomial 49, [102, 18, 16], ⟨49, true, (241487/500000)⟩⟩]
def state31 : List Endpoint := [⟨49, true, (241487/500000)⟩, ⟨14, true, (165299/500000)⟩, ⟨39, true, (34497/62500)⟩, ⟨38, true, (358093/1000000)⟩, ⟨157, true, (190173/1000000)⟩, ⟨278, true, (138787/500000)⟩, ⟨78, true, (19439/100000)⟩, ⟨168, true, (139927/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 50, [6, 19, 14], ⟨89, true, (583887/1000000)⟩⟩, ⟨.polynomial 113, [30, 100, 95], ⟨234, true, (7113/25000)⟩⟩, ⟨.polynomial 53, [11, 99, 53], ⟨245, true, (24029/62500)⟩⟩, ⟨.polynomial 55, [100, 8, 56], ⟨258, true, (289151/500000)⟩⟩, ⟨.polynomial 114, [60, 20, 8], ⟨135, true, (641027/1000000)⟩⟩, ⟨.polynomial 59, [21, 94, 20], ⟨139, true, (275239/500000)⟩⟩, ⟨.polynomial 60, [97, 96, 19], ⟨389, true, (348227/1000000)⟩⟩, ⟨.polynomial 61, [93, 18, 90], ⟨148, true, (83623/250000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (83623/250000)⟩, ⟨389, true, (348227/1000000)⟩, ⟨139, true, (275239/500000)⟩, ⟨135, true, (641027/1000000)⟩, ⟨258, true, (289151/500000)⟩, ⟨245, true, (24029/62500)⟩, ⟨234, true, (7113/25000)⟩, ⟨89, true, (583887/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨148, true, (83623/250000)⟩, ⟨389, true, (348227/1000000)⟩, ⟨139, true, (275239/500000)⟩, ⟨135, true, (641027/1000000)⟩, ⟨258, true, (289151/500000)⟩, ⟨245, true, (24029/62500)⟩, ⟨234, true, (7113/25000)⟩, ⟨89, true, (583887/1000000)⟩, ⟨49, true, (241487/500000)⟩, ⟨14, true, (165299/500000)⟩, ⟨39, true, (34497/62500)⟩, ⟨38, true, (358093/1000000)⟩, ⟨278, true, (138787/500000)⟩, ⟨168, true, (139927/1000000)⟩, ⟨13, true, (200941/1000000)⟩, ⟨247, true, (70847/500000)⟩, ⟨567, true, (128327/1000000)⟩, ⟨478, true, (37123/250000)⟩, ⟨279, true, (32409/200000)⟩, ⟨789, true, (103767/500000)⟩, ⟨179, true, (4017/20000)⟩, ⟨137, true, (64157/250000)⟩, ⟨479, true, (208011/1000000)⟩, ⟨17, true, (72299/500000)⟩, ⟨79, true, (181963/1000000)⟩, ⟨237, true, (240767/1000000)⟩, ⟨589, true, (87737/500000)⟩, ⟨59, true, (154329/1000000)⟩, ⟨345, true, (72101/500000)⟩, ⟨489, true, (152557/1000000)⟩, ⟨145, true, (28913/200000)⟩, ⟨36, true, (172093/1000000)⟩, ⟨378, true, (142959/500000)⟩, ⟨349, true, (16849/40000)⟩, ⟨347, true, (41523/125000)⟩, ⟨37, true, (276989/1000000)⟩, ⟨146, false, (572909/1000000)⟩, ⟨357, false, (186237/500000)⟩, ⟨167, true, (32317/250000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨345, false, (199710762771/500000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (56991312317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 38, 44, 47, 48, 55, 57, 60, 63, 70, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 100, [38, 20, 56], ⟨169, true, (211559/500000)⟩⟩, ⟨.polynomial 101, [58, 21, 20], ⟨189, true, (62673/125000)⟩⟩, ⟨.polynomial 64, [34, 39], ⟨358, true, (36363/200000)⟩⟩, ⟨.polynomial 65, [37, 46], ⟨357, true, (40497/200000)⟩⟩, ⟨.polynomial 102, [3, 40], ⟨149, true, (186159/1000000)⟩⟩, ⟨.polynomial 67, [11], ⟨123, true, (7113/25000)⟩⟩, ⟨.polynomial 69, [36], ⟨134, false, (171087/200000)⟩⟩, ⟨.polynomial 115, [35], ⟨135, false, (427899/500000)⟩⟩]
def state33 : List Endpoint := [⟨135, false, (427899/500000)⟩, ⟨134, false, (171087/200000)⟩, ⟨123, true, (7113/25000)⟩, ⟨149, true, (186159/1000000)⟩, ⟨357, true, (40497/200000)⟩, ⟨358, true, (36363/200000)⟩, ⟨189, true, (62673/125000)⟩, ⟨169, true, (211559/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 115, [11], ⟨345, false, (358973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 74, 84, 40, 85, 43, 26], ⟨467, true, (19213/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 75, 85, 41, 18, 43, 39], ⟨469, true, (129467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 76, 86, 42, 34, 32, 68], ⟨167, true, (8201/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [65, 77, 87, 43, 19, 13], ⟨689, true, (165511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [65, 35, 37, 89, 88, 72, 0], ⟨678, true, (50843/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [64, 10, 84, 39, 20, 61], ⟨247, false, (318537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [65, 11, 85, 40, 89, 60], ⟨278, false, (114283/250000)⟩⟩]
def state34 : List Endpoint := [⟨278, false, (114283/250000)⟩, ⟨247, false, (318537/1000000)⟩, ⟨678, true, (50843/500000)⟩, ⟨689, true, (165511/1000000)⟩, ⟨167, true, (8201/62500)⟩, ⟨469, true, (129467/500000)⟩, ⟨467, true, (19213/125000)⟩, ⟨345, false, (358973/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [66, 12, 86, 41, 65, 58], ⟨378, false, (84039/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [67, 13, 87, 42, 88, 20], ⟨157, true, (96669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [66, 81, 36, 43, 22, 15, 44], ⟨578, true, (2279/10000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [64, 0, 31, 89, 96, 46, 26], ⟨79, true, (183941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [65, 1, 32, 90, 71, 11, 87], ⟨347, false, (448383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [66, 2, 33, 91, 71, 18], ⟨357, false, (365939/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [66, 41, 40, 34, 27, 84, 83], ⟨457, true, (163509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [16, 83, 44, 57, 17, 96], ⟨127, true, (20973/100000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (20973/100000)⟩, ⟨457, true, (163509/1000000)⟩, ⟨357, false, (365939/1000000)⟩, ⟨347, false, (448383/1000000)⟩, ⟨79, true, (183941/1000000)⟩, ⟨578, true, (2279/10000)⟩, ⟨157, true, (96669/500000)⟩, ⟨378, false, (84039/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [17, 84, 45, 58, 15, 63], ⟨457, false, (28839/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [18, 85, 46, 59, 18], ⟨147, false, (266623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [5, 16, 92, 94, 32, 51], ⟨236, true, (2179/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 17, 93, 95, 96, 48], ⟨136, true, (197171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [7, 18, 94, 96, 19, 3], ⟨456, false, (51583/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [8, 19, 95, 97, 22, 3], ⟨146, false, (555881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [22, 12, 51, 26, 111, 109, 108], ⟨27, true, (60519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 13, 52, 27, 98, 93, 31], ⟨478, true, (150137/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (150137/1000000)⟩, ⟨27, true, (60519/500000)⟩, ⟨146, false, (555881/1000000)⟩, ⟨456, false, (51583/200000)⟩, ⟨136, true, (197171/1000000)⟩, ⟨236, true, (2179/20000)⟩, ⟨147, false, (266623/1000000)⟩, ⟨457, false, (28839/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [15, 18, 97, 98, 67, 43], ⟨36, true, (1757/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [3, 21, 23, 93, 72, 4], ⟨457, false, (56431/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [74, 53, 54, 91, 48, 45, 44], ⟨37, true, (60483/200000)⟩⟩, ⟨.polynomial 0, [2, 110, 100], ⟨38, true, (3617/10000)⟩⟩, ⟨.polynomial 1, [1, 16, 99], ⟨39, true, (144839/250000)⟩⟩, ⟨.polynomial 104, [10, 109, 105], ⟨234, true, (5899/20000)⟩⟩, ⟨.polynomial 2, [63, 108, 34], ⟨235, true, (134063/250000)⟩⟩, ⟨.polynomial 74, [54, 109, 16], ⟨245, true, (398203/1000000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (398203/1000000)⟩, ⟨235, true, (134063/250000)⟩, ⟨234, true, (5899/20000)⟩, ⟨39, true, (144839/250000)⟩, ⟨38, true, (3617/10000)⟩, ⟨37, true, (60483/200000)⟩, ⟨457, false, (56431/250000)⟩, ⟨36, true, (1757/10000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨245, true, (398203/1000000)⟩, ⟨235, true, (134063/250000)⟩, ⟨234, true, (5899/20000)⟩, ⟨39, true, (144839/250000)⟩, ⟨38, true, (3617/10000)⟩, ⟨37, true, (60483/200000)⟩, ⟨457, false, (56431/250000)⟩, ⟨478, true, (150137/1000000)⟩, ⟨27, true, (60519/500000)⟩, ⟨146, false, (555881/1000000)⟩, ⟨136, true, (197171/1000000)⟩, ⟨127, true, (20973/100000)⟩, ⟨457, true, (163509/1000000)⟩, ⟨357, false, (365939/1000000)⟩, ⟨347, false, (448383/1000000)⟩, ⟨578, true, (2279/10000)⟩, ⟨157, true, (96669/500000)⟩, ⟨378, false, (84039/250000)⟩, ⟨278, false, (114283/250000)⟩, ⟨247, false, (318537/1000000)⟩, ⟨678, true, (50843/500000)⟩, ⟨689, true, (165511/1000000)⟩, ⟨167, true, (8201/62500)⟩, ⟨469, true, (129467/500000)⟩, ⟨467, true, (19213/125000)⟩, ⟨345, false, (358973/1000000)⟩, ⟨135, false, (427899/500000)⟩, ⟨134, false, (171087/200000)⟩, ⟨123, true, (7113/25000)⟩, ⟨149, true, (186159/1000000)⟩, ⟨357, true, (40497/200000)⟩, ⟨358, true, (36363/200000)⟩, ⟨189, true, (62673/125000)⟩, ⟨139, true, (275239/500000)⟩, ⟨14, true, (165299/500000)⟩, ⟨278, true, (138787/500000)⟩, ⟨168, true, (139927/1000000)⟩, ⟨247, true, (70847/500000)⟩, ⟨567, true, (128327/1000000)⟩, ⟨179, true, (4017/20000)⟩, ⟨137, true, (64157/250000)⟩, ⟨237, true, (240767/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨245, false, (296704413159/500000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 49, 52, 53, 55, 56, 60, 61, 65, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 118, 119, 120, 121] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 75, [72, 35, 15], ⟨258, true, (299237/500000)⟩⟩, ⟨.polynomial 77, [71, 69, 25], ⟨347, true, (42463/125000)⟩⟩, ⟨.polynomial 3, [72, 68, 25], ⟨349, true, (222467/500000)⟩⟩, ⟨.polynomial 105, [33, 43, 19], ⟨135, true, (652451/1000000)⟩⟩, ⟨.polynomial 78, [14, 71, 40], ⟨138, true, (215049/500000)⟩⟩, ⟨.polynomial 80, [73, 72, 25], ⟨378, true, (143843/500000)⟩⟩, ⟨.polynomial 81, [73, 72, 27], ⟨389, true, (351511/1000000)⟩⟩, ⟨.polynomial 82, [69, 14, 66], ⟨148, true, (336137/1000000)⟩⟩]
def state38 : List Endpoint := [⟨148, true, (336137/1000000)⟩, ⟨389, true, (351511/1000000)⟩, ⟨378, true, (143843/500000)⟩, ⟨138, true, (215049/500000)⟩, ⟨135, true, (652451/1000000)⟩, ⟨349, true, (222467/500000)⟩, ⟨347, true, (42463/125000)⟩, ⟨258, true, (299237/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 83, [24, 46, 30], ⟨156, true, (452881/1000000)⟩⟩, ⟨.polynomial 84, [25, 24, 68], ⟨158, true, (257119/500000)⟩⟩, ⟨.polynomial 106, [32, 49, 68], ⟨169, true, (212533/500000)⟩⟩, ⟨.polynomial 85, [16, 78, 15, 79, 28], ⟨36, true, (45933/250000)⟩⟩, ⟨.polynomial 107, [14, 80, 53, 82, 26], ⟨236, true, (55557/500000)⟩⟩, ⟨.polynomial 108, [13, 42, 88, 76, 61], ⟨145, true, (39241/250000)⟩⟩, ⟨.polynomial 86, [78, 43, 77, 6, 56], ⟨489, true, (158737/1000000)⟩⟩, ⟨.polynomial 116, [16, 79, 15, 46, 62], ⟨345, true, (155807/1000000)⟩⟩]
def state39 : List Endpoint := [⟨345, true, (155807/1000000)⟩, ⟨489, true, (158737/1000000)⟩, ⟨145, true, (39241/250000)⟩, ⟨236, true, (55557/500000)⟩, ⟨36, true, (45933/250000)⟩, ⟨169, true, (212533/500000)⟩, ⟨158, true, (257119/500000)⟩, ⟨156, true, (452881/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [89, 46, 88, 12, 68], ⟨157, true, (38957/200000)⟩⟩, ⟨.polynomial 9, [17, 77, 90, 80, 59], ⟨259, true, (122297/500000)⟩⟩, ⟨.polynomial 10, [2, 78, 14, 81, 60], ⟨359, true, (245647/1000000)⟩⟩, ⟨.polynomial 117, [31, 79, 82, 2, 61], ⟨579, true, (108893/1000000)⟩⟩, ⟨.polynomial 11, [84, 80, 83, 10, 62], ⟨589, true, (23069/125000)⟩⟩, ⟨.polynomial 110, [58, 51, 93, 19, 27], ⟨237, true, (133533/500000)⟩⟩, ⟨.polynomial 23, [27, 4, 87, 101, 25, 94, 74], ⟨79, true, (49441/250000)⟩⟩, ⟨.polynomial 24, [57, 95, 85, 102, 100, 96, 72], ⟨17, true, (72381/500000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (72381/500000)⟩, ⟨79, true, (49441/250000)⟩, ⟨237, true, (133533/500000)⟩, ⟨589, true, (23069/125000)⟩, ⟨579, true, (108893/1000000)⟩, ⟨359, true, (245647/1000000)⟩, ⟨259, true, (122297/500000)⟩, ⟨157, true, (38957/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 26, [22, 6, 89, 24, 21, 96, 76], ⟨479, true, (27497/125000)⟩⟩, ⟨.polynomial 27, [84, 26, 19, 98, 20, 97, 72], ⟨137, true, (131787/500000)⟩⟩, ⟨.polynomial 28, [0, 8, 91, 99, 59, 98, 78], ⟨179, true, (41809/200000)⟩⟩, ⟨.polynomial 29, [21, 9, 20, 99, 92, 26, 79], ⟨789, true, (216181/1000000)⟩⟩, ⟨.polynomial 111, [64, 25, 60, 98, 17, 97, 55], ⟨689, true, (347/2000)⟩⟩, ⟨.polynomial 91, [101, 62, 9, 57, 11, 3, 55], ⟨279, true, (34271/200000)⟩⟩, ⟨.polynomial 118, [29, 95, 9, 8, 12, 24, 76], ⟨357, true, (102177/500000)⟩⟩, ⟨.polynomial 119, [110, 96, 103, 34, 39, 12, 81], ⟨57, true, (137511/1000000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (137511/1000000)⟩, ⟨357, true, (102177/500000)⟩, ⟨279, true, (34271/200000)⟩, ⟨689, true, (347/2000)⟩, ⟨789, true, (216181/1000000)⟩, ⟨179, true, (41809/200000)⟩, ⟨137, true, (131787/500000)⟩, ⟨479, true, (27497/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨57, true, (137511/1000000)⟩, ⟨357, true, (102177/500000)⟩, ⟨279, true, (34271/200000)⟩, ⟨689, true, (347/2000)⟩, ⟨789, true, (216181/1000000)⟩, ⟨179, true, (41809/200000)⟩, ⟨137, true, (131787/500000)⟩, ⟨479, true, (27497/125000)⟩, ⟨17, true, (72381/500000)⟩, ⟨79, true, (49441/250000)⟩, ⟨237, true, (133533/500000)⟩, ⟨589, true, (23069/125000)⟩, ⟨359, true, (245647/1000000)⟩, ⟨157, true, (38957/200000)⟩, ⟨345, true, (155807/1000000)⟩, ⟨489, true, (158737/1000000)⟩, ⟨145, true, (39241/250000)⟩, ⟨236, true, (55557/500000)⟩, ⟨36, true, (45933/250000)⟩, ⟨156, true, (452881/1000000)⟩, ⟨148, true, (336137/1000000)⟩, ⟨389, true, (351511/1000000)⟩, ⟨378, true, (143843/500000)⟩, ⟨349, true, (222467/500000)⟩, ⟨347, true, (42463/125000)⟩, ⟨235, true, (134063/250000)⟩, ⟨234, true, (5899/20000)⟩, ⟨37, true, (60483/200000)⟩, ⟨146, false, (555881/1000000)⟩, ⟨127, true, (20973/100000)⟩, ⟨457, true, (163509/1000000)⟩, ⟨357, false, (365939/1000000)⟩, ⟨578, true, (2279/10000)⟩, ⟨278, false, (114283/250000)⟩, ⟨247, false, (318537/1000000)⟩, ⟨167, true, (8201/62500)⟩, ⟨345, false, (358973/1000000)⟩, ⟨134, false, (171087/200000)⟩, ⟨123, true, (7113/25000)⟩, ⟨189, true, (62673/125000)⟩, ⟨14, true, (165299/500000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 30, 33, 34, 37, 41, 43, 44, 45, 47, 50, 51, 54, 57, 59, 60, 64, 66, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [59, 21, 56, 23, 20, 62, 42], ⟨478, true, (30887/200000)⟩⟩, ⟨.polynomial 94, [20, 63, 36, 13, 14, 64, 43], ⟨567, true, (135573/1000000)⟩⟩, ⟨.polynomial 37, [80, 32, 27, 76, 78, 26, 55], ⟨247, true, (149109/1000000)⟩⟩, ⟨.polynomial 95, [81, 62, 41, 77, 78, 27, 37], ⟨13, true, (1047/5000)⟩⟩, ⟨.polynomial 41, [72, 77, 44, 68, 0, 62, 58], ⟨168, true, (141013/1000000)⟩⟩, ⟨.polynomial 43, [31, 61, 77, 27, 43, 4, 42], ⟨278, true, (283869/1000000)⟩⟩, ⟨.polynomial 112, [76, 10, 35, 17, 75, 45, 50], ⟨157, true, (201929/1000000)⟩⟩, ⟨.polynomial 120, [34, 7, 8], ⟨35, true, (16107/25000)⟩⟩]
def state42 : List Endpoint := [⟨35, true, (16107/25000)⟩, ⟨157, true, (201929/1000000)⟩, ⟨278, true, (283869/1000000)⟩, ⟨168, true, (141013/1000000)⟩, ⟨13, true, (1047/5000)⟩, ⟨247, true, (149109/1000000)⟩, ⟨567, true, (135573/1000000)⟩, ⟨478, true, (30887/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [26, 81, 72], ⟨38, true, (92433/250000)⟩⟩, ⟨.polynomial 46, [36, 18, 71], ⟨39, true, (593179/1000000)⟩⟩, ⟨.polynomial 48, [84, 18, 69], ⟨14, true, (165381/500000)⟩⟩, ⟨.polynomial 49, [85, 20, 18], ⟨49, true, (25537/50000)⟩⟩, ⟨.polynomial 113, [29, 83, 79], ⟨234, true, (148557/500000)⟩⟩, ⟨.polynomial 121, [23, 46, 35], ⟨238, true, (4881/50000)⟩⟩, ⟨.polynomial 53, [11, 83, 44], ⟨245, true, (202809/500000)⟩⟩, ⟨.polynomial 55, [84, 9, 47], ⟨258, true, (604769/1000000)⟩⟩]
def state43 : List Endpoint := [⟨258, true, (604769/1000000)⟩, ⟨245, true, (202809/500000)⟩, ⟨238, true, (4881/50000)⟩, ⟨234, true, (148557/500000)⟩, ⟨49, true, (25537/50000)⟩, ⟨14, true, (165381/500000)⟩, ⟨39, true, (593179/1000000)⟩, ⟨38, true, (92433/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 99, [40, 22, 75], ⟨134, true, (348139/500000)⟩⟩, ⟨.polynomial 114, [18, 23, 10], ⟨135, true, (669857/1000000)⟩⟩, ⟨.polynomial 59, [60, 80, 23], ⟨137, false, (94997/250000)⟩⟩, ⟨.polynomial 59, [25, 81, 24], ⟨139, true, (565619/1000000)⟩⟩, ⟨.polynomial 60, [84, 83, 23], ⟨389, true, (719/2000)⟩⟩, ⟨.polynomial 61, [80, 20, 77], ⟨148, true, (68087/200000)⟩⟩, ⟨.polynomial 100, [57, 27, 77], ⟨169, true, (433261/1000000)⟩⟩, ⟨.polynomial 101, [79, 28, 27], ⟨189, true, (259113/500000)⟩⟩]
def state44 : List Endpoint := [⟨189, true, (259113/500000)⟩, ⟨169, true, (433261/1000000)⟩, ⟨148, true, (68087/200000)⟩, ⟨389, true, (719/2000)⟩, ⟨139, true, (565619/1000000)⟩, ⟨137, false, (94997/250000)⟩, ⟨135, true, (669857/1000000)⟩, ⟨134, true, (348139/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [46, 55], ⟨358, true, (184777/1000000)⟩⟩, ⟨.polynomial 65, [49, 61], ⟨357, true, (220501/1000000)⟩⟩, ⟨.polynomial 102, [3, 54], ⟨149, true, (98917/500000)⟩⟩, ⟨.polynomial 67, [14], ⟨123, true, (148557/500000)⟩⟩, ⟨.polynomial 69, [44], ⟨134, false, (210759/250000)⟩⟩, ⟨.polynomial 69, [12], ⟨145, false, (151861/500000)⟩⟩, ⟨.polynomial 115, [44], ⟨135, false, (844193/1000000)⟩⟩, ⟨.polynomial 115, [13], ⟨345, false, (330143/1000000)⟩⟩]
def state45 : List Endpoint := [⟨345, false, (330143/1000000)⟩, ⟨135, false, (844193/1000000)⟩, ⟨145, false, (151861/500000)⟩, ⟨134, false, (210759/250000)⟩, ⟨123, true, (148557/500000)⟩, ⟨149, true, (98917/500000)⟩, ⟨357, true, (220501/1000000)⟩, ⟨358, true, (184777/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [84, 96, 105, 50, 21, 15, 10], ⟨146, true, (199529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 97, 106, 51, 107, 57, 32], ⟨467, true, (158357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [86, 98, 107, 52, 22, 57, 49], ⟨469, true, (272059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 99, 108, 53, 43, 41, 91], ⟨167, true, (132479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [87, 43, 45, 110, 109, 94, 39], ⟨678, true, (102643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [86, 11, 106, 47, 113, 29], ⟨57, true, (68813/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [87, 12, 107, 48, 87], ⟨237, false, (420673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [88, 13, 108, 49, 25, 84], ⟨278, false, (43729/100000)⟩⟩]
def state46 : List Endpoint := [⟨278, false, (43729/100000)⟩, ⟨237, false, (420673/1000000)⟩, ⟨57, true, (68813/500000)⟩, ⟨678, true, (102643/1000000)⟩, ⟨167, true, (132479/1000000)⟩, ⟨469, true, (272059/1000000)⟩, ⟨467, true, (158357/1000000)⟩, ⟨146, true, (199529/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨278, false, (43729/100000)⟩, ⟨237, false, (420673/1000000)⟩, ⟨57, true, (68813/500000)⟩, ⟨678, true, (102643/1000000)⟩, ⟨167, true, (132479/1000000)⟩, ⟨469, true, (272059/1000000)⟩, ⟨467, true, (158357/1000000)⟩, ⟨146, true, (199529/500000)⟩, ⟨345, false, (330143/1000000)⟩, ⟨135, false, (844193/1000000)⟩, ⟨145, false, (151861/500000)⟩, ⟨134, false, (210759/250000)⟩, ⟨123, true, (148557/500000)⟩, ⟨149, true, (98917/500000)⟩, ⟨357, true, (220501/1000000)⟩, ⟨358, true, (184777/1000000)⟩, ⟨189, true, (259113/500000)⟩, ⟨148, true, (68087/200000)⟩, ⟨389, true, (719/2000)⟩, ⟨139, true, (565619/1000000)⟩, ⟨137, false, (94997/250000)⟩, ⟨135, true, (669857/1000000)⟩, ⟨134, true, (348139/500000)⟩, ⟨258, true, (604769/1000000)⟩, ⟨245, true, (202809/500000)⟩, ⟨234, true, (148557/500000)⟩, ⟨39, true, (593179/1000000)⟩, ⟨38, true, (92433/250000)⟩, ⟨278, true, (283869/1000000)⟩, ⟨168, true, (141013/1000000)⟩, ⟨13, true, (1047/5000)⟩, ⟨247, true, (149109/1000000)⟩, ⟨567, true, (135573/1000000)⟩, ⟨279, true, (34271/200000)⟩, ⟨789, true, (216181/1000000)⟩, ⟨179, true, (41809/200000)⟩, ⟨137, true, (131787/500000)⟩, ⟨17, true, (72381/500000)⟩, ⟨79, true, (49441/250000)⟩, ⟨237, true, (133533/500000)⟩, ⟨589, true, (23069/125000)⟩, ⟨347, true, (42463/125000)⟩, ⟨37, true, (60483/200000)⟩, ⟨189, false, (316374883059/500000000000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨358, false, (77669624919/200000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨238, false, (37747189123/100000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨234, false, (157466006607/250000000000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (298001/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 34, 35, 36, 37, 38, 42, 44, 45, 46, 48, 49, 50, 51, 64, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [51, 14, 69, 39, 50, 45], ⟨378, false, (335889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,1, false⟩, [52, 15, 70, 40, 73, 23, 11], ⟨147, true, (93173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [53, 16, 71, 41, 72, 23], ⟨157, true, (206967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [52, 66, 36, 42, 26, 18, 43], ⟨578, true, (118917/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [51, 0, 32, 73, 56, 12, 71], ⟨347, false, (435781/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 39, 38, 33, 29, 67, 66], ⟨457, true, (171777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [17, 4, 42, 47, 18, 78], ⟨127, true, (27397/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [18, 5, 43, 48, 15, 17], ⟨457, false, (108139/500000)⟩⟩]
def state47 : List Endpoint := [⟨457, false, (108139/500000)⟩, ⟨127, true, (27397/125000)⟩, ⟨457, true, (171777/1000000)⟩, ⟨347, false, (435781/1000000)⟩, ⟨578, true, (118917/500000)⟩, ⟨157, true, (206967/1000000)⟩, ⟨147, true, (93173/1000000)⟩, ⟨378, false, (335889/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, true⟩, [19, 6, 44, 49, 17, 18], ⟨157, false, (167523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [4, 15, 75, 77, 34, 48], ⟨236, true, (120401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [5, 16, 76, 78, 32, 46], ⟨136, true, (204841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [6, 17, 77, 79, 19, 3], ⟨456, false, (58847/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, true⟩, [7, 18, 78, 80, 21, 22, 3], ⟨156, false, (124039/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 10, 49, 27, 80, 75, 30], ⟨478, true, (157629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [13, 17, 79, 80, 56, 41], ⟨36, true, (93051/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [2, 19, 47, 12, 25, 3], ⟨457, false, (216041/1000000)⟩⟩]
def state48 : List Endpoint := [⟨457, false, (216041/1000000)⟩, ⟨36, true, (93051/500000)⟩, ⟨478, true, (157629/1000000)⟩, ⟨156, false, (124039/200000)⟩, ⟨456, false, (58847/250000)⟩, ⟨136, true, (204841/1000000)⟩, ⟨236, true, (120401/1000000)⟩, ⟨157, false, (167523/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [59, 50, 51, 74, 46, 43, 42], ⟨37, true, (39847/125000)⟩⟩, ⟨.polynomial 122, [0, 19, 31], ⟨35, true, (676903/1000000)⟩⟩, ⟨.polynomial 0, [3, 91, 83], ⟨38, true, (186051/500000)⟩⟩, ⟨.polynomial 1, [2, 57, 82], ⟨39, true, (30477/50000)⟩⟩, ⟨.polynomial 71, [94, 57, 18], ⟨14, true, (66187/200000)⟩⟩, ⟨.polynomial 104, [11, 92, 89], ⟨234, true, (306401/1000000)⟩⟩, ⟨.polynomial 2, [61, 91, 36], ⟨235, true, (580567/1000000)⟩⟩, ⟨.polynomial 74, [54, 92, 17], ⟨245, true, (206943/500000)⟩⟩]
def state49 : List Endpoint := [⟨245, true, (206943/500000)⟩, ⟨235, true, (580567/1000000)⟩, ⟨234, true, (306401/1000000)⟩, ⟨14, true, (66187/200000)⟩, ⟨39, true, (30477/50000)⟩, ⟨38, true, (186051/500000)⟩, ⟨35, true, (676903/1000000)⟩, ⟨37, true, (39847/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 75, [93, 52, 20], ⟨258, true, (614703/1000000)⟩⟩, ⟨.polynomial 76, [93, 14, 32], ⟨134, true, (696899/1000000)⟩⟩, ⟨.polynomial 77, [94, 92, 32], ⟨347, true, (344357/1000000)⟩⟩, ⟨.polynomial 3, [95, 91, 32], ⟨349, true, (458059/1000000)⟩⟩, ⟨.polynomial 105, [42, 64, 25], ⟨135, true, (345521/500000)⟩⟩, ⟨.polynomial 78, [18, 94, 58], ⟨138, true, (219427/500000)⟩⟩, ⟨.polynomial 80, [96, 95, 33], ⟨378, true, (288643/1000000)⟩⟩, ⟨.polynomial 82, [29, 17, 89], ⟨148, true, (171901/500000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (171901/500000)⟩, ⟨378, true, (288643/1000000)⟩, ⟨138, true, (219427/500000)⟩, ⟨135, true, (345521/500000)⟩, ⟨349, true, (458059/1000000)⟩, ⟨347, true, (344357/1000000)⟩, ⟨134, true, (696899/1000000)⟩, ⟨258, true, (614703/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨148, true, (171901/500000)⟩, ⟨378, true, (288643/1000000)⟩, ⟨138, true, (219427/500000)⟩, ⟨135, true, (345521/500000)⟩, ⟨349, true, (458059/1000000)⟩, ⟨347, true, (344357/1000000)⟩, ⟨134, true, (696899/1000000)⟩, ⟨258, true, (614703/1000000)⟩, ⟨245, true, (206943/500000)⟩, ⟨235, true, (580567/1000000)⟩, ⟨234, true, (306401/1000000)⟩, ⟨14, true, (66187/200000)⟩, ⟨39, true, (30477/50000)⟩, ⟨38, true, (186051/500000)⟩, ⟨35, true, (676903/1000000)⟩, ⟨37, true, (39847/125000)⟩, ⟨457, false, (216041/1000000)⟩, ⟨127, true, (27397/125000)⟩, ⟨457, true, (171777/1000000)⟩, ⟨578, true, (118917/500000)⟩, ⟨157, true, (206967/1000000)⟩, ⟨147, true, (93173/1000000)⟩, ⟨378, false, (335889/1000000)⟩, ⟨278, false, (43729/100000)⟩, ⟨237, false, (420673/1000000)⟩, ⟨167, true, (132479/1000000)⟩, ⟨345, false, (330143/1000000)⟩, ⟨135, false, (844193/1000000)⟩, ⟨145, false, (151861/500000)⟩, ⟨134, false, (210759/250000)⟩, ⟨123, true, (148557/500000)⟩, ⟨149, true, (98917/500000)⟩, ⟨357, true, (220501/1000000)⟩, ⟨358, true, (184777/1000000)⟩, ⟨189, true, (259113/500000)⟩, ⟨389, true, (719/2000)⟩, ⟨139, true, (565619/1000000)⟩, ⟨137, false, (94997/250000)⟩, ⟨168, true, (141013/1000000)⟩, ⟨247, true, (149109/1000000)⟩, ⟨567, true, (135573/1000000)⟩, ⟨179, true, (41809/200000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨249, false, (206348416197/250000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨235, false, (367087/500000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨124, true, (298001/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 28, 29, 30, 31, 32, 33, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 61, 63, 64, 67, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 83, [20, 40, 25], ⟨156, true, (475019/1000000)⟩⟩, ⟨.polynomial 84, [21, 20, 54], ⟨158, true, (537801/1000000)⟩⟩, ⟨.polynomial 106, [27, 43, 54], ⟨169, true, (108631/250000)⟩⟩, ⟨.polynomial 85, [18, 63, 16, 64, 25], ⟨36, true, (23911/125000)⟩⟩, ⟨.polynomial 108, [12, 35, 70, 60, 49], ⟨145, true, (33271/200000)⟩⟩, ⟨.polynomial 7, [75, 37, 19, 69, 52], ⟨57, true, (141759/1000000)⟩⟩, ⟨.polynomial 116, [15, 63, 14, 39, 50], ⟨345, true, (83127/500000)⟩⟩, ⟨.polynomial 8, [72, 39, 71, 10, 54], ⟨157, true, (209651/1000000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (209651/1000000)⟩, ⟨345, true, (83127/500000)⟩, ⟨57, true, (141759/1000000)⟩, ⟨145, true, (33271/200000)⟩, ⟨36, true, (23911/125000)⟩, ⟨169, true, (108631/250000)⟩, ⟨158, true, (537801/1000000)⟩, ⟨156, true, (475019/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 9, [16, 62, 73, 64, 36], ⟨259, true, (25123/100000)⟩⟩, ⟨.polynomial 10, [2, 63, 12, 65, 37], ⟨359, true, (32813/125000)⟩⟩, ⟨.polynomial 117, [28, 64, 66, 2, 38], ⟨579, true, (116793/1000000)⟩⟩, ⟨.polynomial 11, [68, 65, 67, 9, 39], ⟨589, true, (193151/1000000)⟩⟩, ⟨.polynomial 123, [80, 44, 6, 17, 28], ⟨37, true, (2567/8000)⟩⟩, ⟨.polynomial 124, [81, 5, 7, 34, 29], ⟨17, true, (75693/500000)⟩⟩, ⟨.polynomial 110, [53, 46, 78, 19, 30], ⟨237, true, (300423/1000000)⟩⟩, ⟨.polynomial 110, [39, 31, 79, 20, 47], ⟨247, false, (133463/500000)⟩⟩]
def state52 : List Endpoint := [⟨247, false, (133463/500000)⟩, ⟨237, true, (300423/1000000)⟩, ⟨17, true, (75693/500000)⟩, ⟨37, true, (2567/8000)⟩, ⟨589, true, (193151/1000000)⟩, ⟨579, true, (116793/1000000)⟩, ⟨359, true, (32813/125000)⟩, ⟨259, true, (25123/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 125, [39, 53, 1, 69, 17], ⟨127, false, (478881/1000000)⟩⟩, ⟨.polynomial 23, [4, 8, 75, 87, 29, 81, 64], ⟨79, true, (105319/500000)⟩⟩, ⟨.polynomial 26, [23, 9, 76, 26, 22, 82, 65], ⟨479, true, (3567/15625)⟩⟩, ⟨.polynomial 27, [72, 28, 20, 84, 21, 83, 63], ⟨137, true, (270359/1000000)⟩⟩, ⟨.polynomial 29, [21, 11, 55, 84, 78, 27, 67], ⟨789, true, (222177/1000000)⟩⟩, ⟨.polynomial 111, [59, 25, 55, 84, 18, 83, 50], ⟨689, true, (181721/1000000)⟩⟩, ⟨.polynomial 91, [86, 58, 11, 52, 13, 2, 49], ⟨279, true, (91937/500000)⟩⟩, ⟨.polynomial 36, [44, 58, 76, 27, 23, 81, 65], ⟨478, true, (158451/1000000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (158451/1000000)⟩, ⟨279, true, (91937/500000)⟩, ⟨689, true, (181721/1000000)⟩, ⟨789, true, (222177/1000000)⟩, ⟨137, true, (270359/1000000)⟩, ⟨479, true, (3567/15625)⟩, ⟨79, true, (105319/500000)⟩, ⟨127, false, (478881/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨478, true, (158451/1000000)⟩, ⟨279, true, (91937/500000)⟩, ⟨689, true, (181721/1000000)⟩, ⟨789, true, (222177/1000000)⟩, ⟨137, true, (270359/1000000)⟩, ⟨479, true, (3567/15625)⟩, ⟨79, true, (105319/500000)⟩, ⟨127, false, (478881/1000000)⟩, ⟨247, false, (133463/500000)⟩, ⟨237, true, (300423/1000000)⟩, ⟨17, true, (75693/500000)⟩, ⟨589, true, (193151/1000000)⟩, ⟨359, true, (32813/125000)⟩, ⟨157, true, (209651/1000000)⟩, ⟨145, true, (33271/200000)⟩, ⟨36, true, (23911/125000)⟩, ⟨156, true, (475019/1000000)⟩, ⟨378, true, (288643/1000000)⟩, ⟨347, true, (344357/1000000)⟩, ⟨134, true, (696899/1000000)⟩, ⟨235, true, (580567/1000000)⟩, ⟨234, true, (306401/1000000)⟩, ⟨14, true, (66187/200000)⟩, ⟨127, true, (27397/125000)⟩, ⟨457, true, (171777/1000000)⟩, ⟨578, true, (118917/500000)⟩, ⟨278, false, (43729/100000)⟩, ⟨237, false, (420673/1000000)⟩, ⟨167, true, (132479/1000000)⟩, ⟨345, false, (330143/1000000)⟩, ⟨145, false, (151861/500000)⟩, ⟨134, false, (210759/250000)⟩, ⟨123, true, (148557/500000)⟩, ⟨357, true, (220501/1000000)⟩, ⟨189, true, (259113/500000)⟩, ⟨139, false, (170508141579/250000000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨235, false, (367087/500000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨34, false, (32553366263/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨124, true, (298001/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 19, 20, 23, 25, 29, 30, 33, 34, 35, 41, 42, 43, 47, 48, 49, 50, 52, 53, 54, 56, 58, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 94, [16, 49, 28, 12, 13, 50, 35], ⟨567, true, (36087/250000)⟩⟩, ⟨.polynomial 126, [34, 57, 55, 20, 28, 31, 40], ⟨147, true, (93251/1000000)⟩⟩, ⟨.polynomial 37, [64, 26, 22, 60, 62, 20, 44], ⟨247, true, (77897/500000)⟩⟩, ⟨.polynomial 95, [65, 1, 35, 61, 62, 21, 11], ⟨13, true, (51197/200000)⟩⟩, ⟨.polynomial 41, [23, 61, 26, 55, 0, 50, 47], ⟨168, true, (73353/500000)⟩⟩, ⟨.polynomial 43, [26, 49, 61, 22, 37, 5, 36], ⟨278, true, (146853/500000)⟩⟩, ⟨.polynomial 112, [61, 9, 29, 17, 60, 40, 42], ⟨157, true, (105413/500000)⟩⟩, ⟨.polynomial 127, [16, 15, 25], ⟨234, true, (188927/500000)⟩⟩]
def state54 : List Endpoint := [⟨234, true, (188927/500000)⟩, ⟨157, true, (105413/500000)⟩, ⟨278, true, (146853/500000)⟩, ⟨168, true, (73353/500000)⟩, ⟨13, true, (51197/200000)⟩, ⟨247, true, (77897/500000)⟩, ⟨147, true, (93251/1000000)⟩, ⟨567, true, (36087/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [17, 62, 41], ⟨235, true, (153481/250000)⟩⟩, ⟨.polynomial 51, [48, 18, 63], ⟨357, false, (340751/1000000)⟩⟩, ⟨.polynomial 128, [37, 17, 14], ⟨123, false, (125839/200000)⟩⟩, ⟨.polynomial 121, [20, 37, 28], ⟨238, true, (4743/31250)⟩⟩, ⟨.polynomial 53, [9, 66, 36], ⟨245, true, (420571/1000000)⟩⟩, ⟨.polynomial 55, [67, 7, 38], ⟨258, true, (31227/50000)⟩⟩, ⟨.polynomial 129, [32, 4, 38], ⟨345, true, (175383/1000000)⟩⟩, ⟨.polynomial 99, [33, 19, 13], ⟨134, true, (707967/1000000)⟩⟩]
def state55 : List Endpoint := [⟨134, true, (707967/1000000)⟩, ⟨345, true, (175383/1000000)⟩, ⟨258, true, (31227/50000)⟩, ⟨245, true, (420571/1000000)⟩, ⟨238, true, (4743/31250)⟩, ⟨123, false, (125839/200000)⟩, ⟨357, false, (340751/1000000)⟩, ⟨235, true, (153481/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 114, [49, 20, 9], ⟨135, true, (350843/500000)⟩⟩, ⟨.polynomial 64, [34, 7], ⟨358, true, (96249/500000)⟩⟩, ⟨.polynomial 65, [36, 47], ⟨357, true, (9329/40000)⟩⟩, ⟨.polynomial 67, [11], ⟨123, true, (188927/500000)⟩⟩, ⟨.polynomial 67, [9], ⟨234, false, (125839/200000)⟩⟩, ⟨.polynomial 69, [35], ⟨134, false, (166729/200000)⟩⟩, ⟨.polynomial 69, [6], ⟨145, false, (292033/1000000)⟩⟩, ⟨.polynomial 115, [8], ⟨135, false, (824617/1000000)⟩⟩]
def state56 : List Endpoint := [⟨135, false, (824617/1000000)⟩, ⟨145, false, (292033/1000000)⟩, ⟨134, false, (166729/200000)⟩, ⟨234, false, (125839/200000)⟩, ⟨123, true, (188927/500000)⟩, ⟨357, true, (9329/40000)⟩, ⟨358, true, (96249/500000)⟩, ⟨135, true, (350843/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨135, false, (824617/1000000)⟩, ⟨145, false, (292033/1000000)⟩, ⟨134, false, (166729/200000)⟩, ⟨234, false, (125839/200000)⟩, ⟨123, true, (188927/500000)⟩, ⟨357, true, (9329/40000)⟩, ⟨358, true, (96249/500000)⟩, ⟨135, true, (350843/500000)⟩, ⟨134, true, (707967/1000000)⟩, ⟨258, true, (31227/50000)⟩, ⟨245, true, (420571/1000000)⟩, ⟨238, true, (4743/31250)⟩, ⟨235, true, (153481/250000)⟩, ⟨234, true, (188927/500000)⟩, ⟨278, true, (146853/500000)⟩, ⟨168, true, (73353/500000)⟩, ⟨247, true, (77897/500000)⟩, ⟨567, true, (36087/250000)⟩, ⟨478, true, (158451/1000000)⟩, ⟨279, true, (91937/500000)⟩, ⟨689, true, (181721/1000000)⟩, ⟨789, true, (222177/1000000)⟩, ⟨137, true, (270359/1000000)⟩, ⟨479, true, (3567/15625)⟩, ⟨79, true, (105319/500000)⟩, ⟨237, true, (300423/1000000)⟩, ⟨17, true, (75693/500000)⟩, ⟨589, true, (193151/1000000)⟩, ⟨36, true, (23911/125000)⟩, ⟨347, true, (344357/1000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨239, false, (367087/500000)⟩, ⟨235, false, (367087/500000)⟩, ⟨49, false, (776366160423/1000000000000)⟩, ⟨38, false, (65468625223/125000000000)⟩, ⟨35, false, (172267/200000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨124, true, (298001/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (186502674211/1000000000000)⟩, ⟨24, true, (186264315391/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 39, 42, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 115, [7], ⟨345, false, (149157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 44, 50, 29, 51, 30, 19], ⟨467, true, (161537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 45, 51, 30, 28, 24, 39], ⟨167, true, (6743/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [37, 26, 27, 53, 52, 42, 23], ⟨678, true, (103627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [37, 9, 50, 29, 58, 40], ⟨37, false, (56133/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [38, 10, 51, 30, 38], ⟨237, false, (407949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [39, 11, 52, 31, 17, 37], ⟨278, false, (416829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [40, 12, 53, 32, 10, 6], ⟨347, false, (414097/1000000)⟩⟩]
def state57 : List Endpoint := [⟨347, false, (414097/1000000)⟩, ⟨278, false, (416829/1000000)⟩, ⟨237, false, (407949/1000000)⟩, ⟨37, false, (56133/125000)⟩, ⟨678, true, (103627/1000000)⟩, ⟨167, true, (6743/50000)⟩, ⟨467, true, (161537/1000000)⟩, ⟨345, false, (149157/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [41, 13, 54, 33, 12, 8], ⟨137, false, (84543/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,1, false⟩, [42, 14, 55, 34, 57, 17, 10], ⟨147, true, (116741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [43, 15, 56, 35, 57, 17], ⟨157, true, (109023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [43, 53, 30, 36, 20, 17, 38], ⟨578, true, (247493/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [42, 33, 31, 26, 22, 53, 52], ⟨457, true, (35567/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [15, 3, 35, 42, 67, 66, 64], ⟨27, true, (61623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [16, 4, 36, 43, 13, 15], ⟨457, false, (99487/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, true⟩, [17, 5, 37, 44, 15, 16], ⟨157, false, (77817/250000)⟩⟩]
def state58 : List Endpoint := [⟨157, false, (77817/250000)⟩, ⟨457, false, (99487/500000)⟩, ⟨27, true, (61623/500000)⟩, ⟨457, true, (35567/200000)⟩, ⟨578, true, (247493/1000000)⟩, ⟨157, true, (109023/500000)⟩, ⟨147, true, (116741/1000000)⟩, ⟨137, false, (84543/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 14, 60, 61, 70, 69, 2], ⟨26, true, (60369/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [9, 15, 61, 62, 30, 42], ⟨236, true, (15233/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [10, 16, 62, 63, 26, 40], ⟨136, true, (219717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [11, 17, 63, 64, 18, 4], ⟨456, false, (209007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, true⟩, [12, 18, 64, 65, 20, 21, 4], ⟨156, false, (589717/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [0, 18, 38, 10, 73, 72, 4], ⟨27, true, (62319/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [1, 19, 39, 11, 34, 26, 4], ⟨237, true, (78273/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [2, 20, 40, 12, 24, 3], ⟨457, false, (194551/1000000)⟩⟩]
def state59 : List Endpoint := [⟨457, false, (194551/1000000)⟩, ⟨237, true, (78273/250000)⟩, ⟨27, true, (62319/500000)⟩, ⟨156, false, (589717/1000000)⟩, ⟨456, false, (209007/1000000)⟩, ⟨136, true, (219717/1000000)⟩, ⟨236, true, (15233/100000)⟩, ⟨26, true, (60369/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨457, false, (194551/1000000)⟩, ⟨237, true, (78273/250000)⟩, ⟨27, true, (62319/500000)⟩, ⟨136, true, (219717/1000000)⟩, ⟨457, true, (35567/200000)⟩, ⟨578, true, (247493/1000000)⟩, ⟨157, true, (109023/500000)⟩, ⟨137, false, (84543/250000)⟩, ⟨278, false, (416829/1000000)⟩, ⟨237, false, (407949/1000000)⟩, ⟨37, false, (56133/125000)⟩, ⟨678, true, (103627/1000000)⟩, ⟨467, true, (161537/1000000)⟩, ⟨135, false, (824617/1000000)⟩, ⟨145, false, (292033/1000000)⟩, ⟨123, true, (188927/500000)⟩, ⟨357, true, (9329/40000)⟩, ⟨168, true, (73353/500000)⟩, ⟨247, true, (77897/500000)⟩, ⟨137, true, (270359/1000000)⟩, ⟨289, false, (107235367893/125000000000)⟩, ⟨258, false, (196188757071/250000000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (203295586841/500000000000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 5, 11, 12, 13, 15, 17, 18, 19, 20, 22, 24, 25, 28, 29, 39, 40, 46, 54, 55, 57, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 74] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 2, [1, 31, 16], ⟨235, true, (639317/1000000)⟩⟩, ⟨.polynomial 74, [19, 32, 5], ⟨245, true, (426629/1000000)⟩⟩, ⟨.polynomial 77, [32, 31, 14], ⟨347, true, (347537/1000000)⟩⟩, ⟨.polynomial 78, [6, 31, 20], ⟨138, true, (459423/1000000)⟩⟩, ⟨.polynomial 80, [33, 32, 15], ⟨378, true, (289627/1000000)⟩⟩, ⟨.polynomial 84, [11, 10, 28], ⟨158, true, (558539/1000000)⟩⟩, ⟨.polynomial 130, [5, 25, 21, 22, 19], ⟨237, true, (158237/500000)⟩⟩, ⟨.polynomial 9, [5, 31, 39, 32, 21], ⟨259, true, (4146/15625)⟩⟩]
def state60 : List Endpoint := [⟨259, true, (4146/15625)⟩, ⟨237, true, (158237/500000)⟩, ⟨158, true, (558539/1000000)⟩, ⟨378, true, (289627/1000000)⟩, ⟨138, true, (459423/1000000)⟩, ⟨347, true, (347537/1000000)⟩, ⟨245, true, (426629/1000000)⟩, ⟨235, true, (639317/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 11, [34, 32, 33, 2, 22], ⟨589, true, (207487/1000000)⟩⟩, ⟨.polynomial 131, [11, 6, 42, 2, 19], ⟨247, true, (81/500)⟩⟩, ⟨.polynomial 110, [0, 26, 41, 7, 10], ⟨237, true, (180167/500000)⟩⟩, ⟨.polynomial 110, [20, 11, 42, 8, 27], ⟨247, false, (5043/25000)⟩⟩, ⟨.polynomial 125, [20, 19, 1, 35, 7], ⟨127, false, (370991/1000000)⟩⟩, ⟨.polynomial 27, [36, 12, 8, 45, 9, 44, 34], ⟨137, true, (280269/1000000)⟩⟩, ⟨.polynomial 27, [37, 13, 9, 46, 10, 45, 21], ⟨258, true, (325193/500000)⟩⟩, ⟨.polynomial 118, [0, 42, 6, 4, 7, 10, 35], ⟨357, true, (123619/500000)⟩⟩]
def state61 : List Endpoint := [⟨357, true, (123619/500000)⟩, ⟨258, true, (325193/500000)⟩, ⟨137, true, (280269/1000000)⟩, ⟨127, false, (370991/1000000)⟩, ⟨247, false, (5043/25000)⟩, ⟨237, true, (180167/500000)⟩, ⟨247, true, (81/500)⟩, ⟨589, true, (207487/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨357, true, (123619/500000)⟩, ⟨137, true, (280269/1000000)⟩, ⟨127, false, (370991/1000000)⟩, ⟨247, false, (5043/25000)⟩, ⟨237, true, (180167/500000)⟩, ⟨347, true, (347537/1000000)⟩, ⟨235, false, (367087/500000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 2, 3, 4, 5, 13, 38, 47] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 127, [4, 3, 5], ⟨234, true, (506151/1000000)⟩⟩, ⟨.polynomial 51, [7, 8, 1], ⟨237, false, (24621/62500)⟩⟩, ⟨.polynomial 128, [0, 4, 3], ⟨123, false, (242329/500000)⟩⟩, ⟨.polynomial 67, [2], ⟨123, true, (506151/1000000)⟩⟩]
def state62 : List Endpoint := [⟨123, true, (506151/1000000)⟩, ⟨123, false, (242329/500000)⟩, ⟨237, false, (24621/62500)⟩, ⟨234, true, (506151/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact false_of_endpoints (index := areaIndex (2,3,1))
    (l := 0) (u := 1) (low := (506151/1000000)) (high := (242329/500000))
    hstate62 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRppmmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmm
