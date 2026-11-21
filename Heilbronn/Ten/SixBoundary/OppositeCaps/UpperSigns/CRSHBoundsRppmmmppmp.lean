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

/-! The scalar contradiction of the CR/SH route BoundsRppmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppmp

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (3,4,9) true (26011502391/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26011502391/31500500000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 56, 73, 58, 21], ⟨123, true, (109711/1000000)⟩⟩, ⟨.polynomial 1, [53, 44, 52, 47, 9], ⟨136, true, (6849/62500)⟩⟩, ⟨.polynomial 2, [75, 54, 69, 1, 13], ⟨13, true, (108559/1000000)⟩⟩, ⟨.polynomial 3, [0, 38, 70, 50, 12], ⟨18, true, (24673/200000)⟩⟩, ⟨.polynomial 4, [56, 35, 50, 43, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [57, 30, 52, 41, 8], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [70, 55, 66, 58, 2, 57, 26], ⟨168, true, (10087/100000)⟩⟩, ⟨.polynomial 7, [43, 47, 32, 55, 42, 48, 11], ⟨478, true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨478, true, (112813/1000000)⟩, ⟨168, true, (10087/100000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨18, true, (24673/200000)⟩, ⟨13, true, (108559/1000000)⟩, ⟨136, true, (6849/62500)⟩, ⟨123, true, (109711/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 3, 48, 44, 49, 43, 17], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 9, [60, 32, 52, 44, 57, 2, 14], ⟨469, true, (23199/200000)⟩⟩, ⟨.polynomial 10, [63, 70, 78, 54, 81, 44, 30], ⟨568, true, (103817/1000000)⟩⟩, ⟨.polynomial 11, [63, 71, 78, 55, 8, 45, 31], ⟨168, true, (119839/1000000)⟩⟩, ⟨.polynomial 12, [84, 37, 79, 54, 9, 4, 21], ⟨78, true, (139217/1000000)⟩⟩, ⟨.polynomial 13, [66, 37, 52, 54, 65, 41, 20], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 14, [80, 73, 0], ⟨49, true, (57169/200000)⟩⟩, ⟨.polynomial 15, [80, 2, 44], ⟨58, true, (325217/1000000)⟩⟩]
def state1 : List Endpoint := [⟨58, true, (325217/1000000)⟩, ⟨49, true, (57169/200000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (139217/1000000)⟩, ⟨168, true, (119839/1000000)⟩, ⟨568, true, (103817/1000000)⟩, ⟨469, true, (23199/200000)⟩, ⟨789, true, (95159/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 75, 7], ⟨89, true, (20461/62500)⟩⟩, ⟨.polynomial 17, [26, 11, 53], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 18, [69, 61, 8], ⟨349, true, (60399/200000)⟩⟩, ⟨.polynomial 19, [17, 63, 7], ⟨138, true, (322423/1000000)⟩⟩, ⟨.polynomial 20, [56, 12, 45], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 21, [88, 37], ⟨15, true, (99993/1000000)⟩⟩, ⟨.polynomial 22, [72, 32], ⟨357, true, (1521/10000)⟩⟩, ⟨.polynomial 23, [2, 23], ⟨489, true, (97267/1000000)⟩⟩]
def state2 : List Endpoint := [⟨489, true, (97267/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨15, true, (99993/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (322423/1000000)⟩, ⟨349, true, (60399/200000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (20461/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 25, [77], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, false⟩, [44, 70, 86, 96, 45, 40], ⟨56, false, (29261/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [45, 71, 87, 97, 44, 40], ⟨69, false, (725379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [46, 72, 88, 98, 96, 81, 66], ⟨456, true, (128809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [47, 73, 89, 99, 95, 79, 21], ⟨467, true, (397/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [48, 74, 90, 100, 15, 11, 6], ⟨469, true, (81159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 75, 91, 101, 94, 25, 56], ⟨167, true, (48747/500000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (48747/500000)⟩, ⟨469, true, (81159/500000)⟩, ⟨467, true, (397/3125)⟩, ⟨456, true, (128809/1000000)⟩, ⟨69, false, (725379/1000000)⟩, ⟨56, false, (29261/40000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [50, 76, 92, 102, 15, 72], ⟨689, true, (25073/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [48, 69, 96, 99, 93, 67, 21], ⟨678, true, (48157/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 64, 95, 99, 96, 65, 60], ⟨179, true, (58323/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 57, 94, 96, 103, 6, 72], ⟨457, true, (121437/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 58, 95, 97, 20, 25, 63], ⟨578, true, (124159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 88, 92, 94, 111, 108, 105], ⟨56, true, (78749/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 89, 93, 95, 92, 15, 2], ⟨567, true, (52667/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [21, 9, 84, 90, 36, 106, 102], ⟨16, true, (122057/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (122057/1000000)⟩, ⟨567, true, (52667/500000)⟩, ⟨56, true, (78749/250000)⟩, ⟨578, true, (124159/1000000)⟩, ⟨457, true, (121437/1000000)⟩, ⟨179, true, (58323/500000)⟩, ⟨678, true, (48157/500000)⟩, ⟨689, true, (25073/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (122057/1000000)⟩, ⟨567, true, (52667/500000)⟩, ⟨56, true, (78749/250000)⟩, ⟨578, true, (124159/1000000)⟩, ⟨457, true, (121437/1000000)⟩, ⟨179, true, (58323/500000)⟩, ⟨678, true, (48157/500000)⟩, ⟨689, true, (25073/250000)⟩, ⟨167, true, (48747/500000)⟩, ⟨469, true, (81159/500000)⟩, ⟨467, true, (397/3125)⟩, ⟨69, false, (725379/1000000)⟩, ⟨56, false, (29261/40000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (1521/10000)⟩, ⟨15, true, (99993/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (322423/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨78, true, (139217/1000000)⟩, ⟨168, true, (119839/1000000)⟩, ⟨568, true, (103817/1000000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨13, true, (108559/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨149, false, (232507/500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 27, 28, 29, 31, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 58, 59, 60, 62, 65, 67, 71, 72, 73, 74, 76, 77, 78, 79, 81, 83, 84, 85, 89, 91, 92, 93, 94, 95, 97, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [19, 10, 58, 60, 61, 24], ⟨136, true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [35, 10, 57, 61, 31, 29], ⟨169, false, (11739/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 51, 26, 17, 61, 55, 19], ⟨478, true, (25743/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [32, 48, 0, 54, 38, 62], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 49, 1, 55, 65, 22], ⟨137, true, (3923/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 50, 8, 54, 79, 30, 77], ⟨37, true, (175727/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 51, 9, 55, 8, 6, 72], ⟨67, true, (122373/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [5, 51, 12, 15, 55, 29, 53], ⟨578, true, (6231/50000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (6231/50000)⟩, ⟨67, true, (122373/1000000)⟩, ⟨37, true, (175727/1000000)⟩, ⟨137, true, (3923/31250)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (25743/200000)⟩, ⟨169, false, (11739/20000)⟩, ⟨136, true, (114149/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [50, 2, 77], ⟨357, false, (75971/125000)⟩⟩, ⟨.polynomial 27, [79, 78, 13], ⟨45, true, (307437/1000000)⟩⟩, ⟨.polynomial 28, [79, 30, 2], ⟨58, true, (356837/1000000)⟩⟩, ⟨.polynomial 29, [71, 69, 21], ⟨347, true, (3913/12500)⟩⟩, ⟨.polynomial 30, [72, 68, 21], ⟨349, true, (174159/500000)⟩⟩, ⟨.polynomial 31, [12, 70, 34], ⟨138, true, (81747/250000)⟩⟩, ⟨.polynomial 32, [9, 69, 19], ⟨139, true, (167591/500000)⟩⟩, ⟨.polynomial 33, [73, 72, 21], ⟨378, true, (141157/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (141157/500000)⟩, ⟨139, true, (167591/500000)⟩, ⟨138, true, (81747/250000)⟩, ⟨349, true, (174159/500000)⟩, ⟨347, true, (3913/12500)⟩, ⟨58, true, (356837/1000000)⟩, ⟨45, true, (307437/1000000)⟩, ⟨357, false, (75971/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [73, 72, 23], ⟨389, true, (71573/250000)⟩⟩, ⟨.polynomial 35, [68, 14, 62], ⟨148, true, (62943/200000)⟩⟩, ⟨.polynomial 36, [67, 10, 63], ⟨158, true, (15531/50000)⟩⟩, ⟨.polynomial 37, [27, 24, 63], ⟨169, true, (15357/50000)⟩⟩, ⟨.polynomial 38, [65, 25, 43], ⟨189, true, (60961/200000)⟩⟩, ⟨.polynomial 39, [82, 79, 81, 16, 17], ⟨136, true, (117527/1000000)⟩⟩, ⟨.polynomial 40, [12, 69, 38, 74, 35], ⟨59, true, (61913/500000)⟩⟩, ⟨.polynomial 41, [76, 70, 75, 4, 36], ⟨589, true, (30667/250000)⟩⟩]
def state7 : List Endpoint := [⟨589, true, (30667/250000)⟩, ⟨59, true, (61913/500000)⟩, ⟨136, true, (117527/1000000)⟩, ⟨189, true, (60961/200000)⟩, ⟨169, true, (15357/50000)⟩, ⟨158, true, (15531/50000)⟩, ⟨148, true, (62943/200000)⟩, ⟨389, true, (71573/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [100, 85, 95, 38, 61], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 4, [86, 72, 10, 79, 58], ⟨149, true, (60433/500000)⟩⟩, ⟨.polynomial 5, [87, 71, 12, 77, 55], ⟨137, true, (1261/10000)⟩⟩, ⟨.polynomial 42, [11, 4, 10, 96, 82, 16, 69], ⟨789, true, (54061/500000)⟩⟩, ⟨.polynomial 43, [75, 98, 2, 97, 80, 96, 41], ⟨79, true, (93263/1000000)⟩⟩, ⟨.polynomial 44, [50, 16, 8, 89, 9, 88, 64], ⟨689, true, (56277/500000)⟩⟩, ⟨.polynomial 11, [91, 96, 101, 87, 5, 80, 73], ⟨168, true, (12581/100000)⟩⟩, ⟨.polynomial 12, [106, 76, 102, 15, 6, 28, 66], ⟨78, true, (30031/200000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (30031/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨689, true, (56277/500000)⟩, ⟨79, true, (93263/1000000)⟩, ⟨789, true, (54061/500000)⟩, ⟨137, true, (1261/10000)⟩, ⟨149, true, (60433/500000)⟩, ⟨13, true, (81223/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨78, true, (30031/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨689, true, (56277/500000)⟩, ⟨79, true, (93263/1000000)⟩, ⟨789, true, (54061/500000)⟩, ⟨137, true, (1261/10000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (30667/250000)⟩, ⟨136, true, (117527/1000000)⟩, ⟨169, true, (15357/50000)⟩, ⟨148, true, (62943/200000)⟩, ⟨378, true, (141157/500000)⟩, ⟨347, true, (3913/12500)⟩, ⟨45, true, (307437/1000000)⟩, ⟨357, false, (75971/125000)⟩, ⟨578, true, (6231/50000)⟩, ⟨67, true, (122373/1000000)⟩, ⟨37, true, (175727/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (25743/200000)⟩, ⟨567, true, (52667/500000)⟩, ⟨69, false, (725379/1000000)⟩, ⟨56, false, (29261/40000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (99993/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 14, 16, 20, 22, 23, 24, 25, 26, 28, 29, 33, 43, 44, 45, 48, 58, 59, 61, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [61, 0, 15], ⟨58, true, (14711/40000)⟩⟩, ⟨.polynomial 45, [17, 4, 39], ⟨69, true, (77159/250000)⟩⟩, ⟨.polynomial 19, [10, 51, 3], ⟨138, true, (336337/1000000)⟩⟩, ⟨.polynomial 46, [52, 51, 5], ⟨389, true, (149277/500000)⟩⟩, ⟨.polynomial 47, [15, 18], ⟨358, true, (11459/100000)⟩⟩, ⟨.polynomial 22, [17, 37], ⟨357, true, (85329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [43, 0, 67, 23, 42, 35], ⟨378, false, (48323/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [43, 56, 65, 72, 20, 61, 52], ⟨456, true, (16689/125000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (16689/125000)⟩, ⟨378, false, (48323/100000)⟩, ⟨357, true, (85329/500000)⟩, ⟨358, true, (11459/100000)⟩, ⟨389, true, (149277/500000)⟩, ⟨138, true, (336337/1000000)⟩, ⟨69, true, (77159/250000)⟩, ⟨58, true, (14711/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 57, 66, 73, 70, 20, 27], ⟨467, true, (1353/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 58, 67, 74, 69, 14, 48], ⟨167, true, (49237/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [45, 57, 13, 27, 9, 5, 17], ⟨578, true, (72167/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [45, 54, 71, 73, 69, 53, 12], ⟨678, true, (24263/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [34, 32, 28, 73, 71, 52, 21], ⟨179, true, (120223/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 51, 16, 29, 26, 5, 57], ⟨457, true, (125701/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 66, 70, 71, 69, 8, 0], ⟨567, true, (2171/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [33, 6, 65, 67, 21, 78, 75], ⟨16, true, (67081/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (67081/500000)⟩, ⟨567, true, (2171/20000)⟩, ⟨457, true, (125701/1000000)⟩, ⟨179, true, (120223/1000000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (72167/500000)⟩, ⟨167, true, (49237/500000)⟩, ⟨467, true, (1353/10000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [34, 7, 66, 68, 69, 21], ⟨136, true, (14701/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 58, 22, 11, 68, 62, 27], ⟨478, true, (136169/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 57, 0, 61, 71, 15], ⟨137, true, (63627/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [45, 58, 8, 60, 85, 25, 83], ⟨37, true, (8699/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [45, 24, 7, 59, 4, 78, 18], ⟨67, true, (64257/500000)⟩⟩, ⟨.polynomial 26, [58, 1, 82], ⟨357, false, (28301/50000)⟩⟩, ⟨.polynomial 27, [84, 83, 8], ⟨45, true, (311701/1000000)⟩⟩, ⟨.polynomial 28, [84, 23, 12], ⟨58, true, (387489/1000000)⟩⟩]
def state11 : List Endpoint := [⟨58, true, (387489/1000000)⟩, ⟨45, true, (311701/1000000)⟩, ⟨357, false, (28301/50000)⟩, ⟨67, true, (64257/500000)⟩, ⟨37, true, (8699/40000)⟩, ⟨137, true, (63627/500000)⟩, ⟨478, true, (136169/1000000)⟩, ⟨136, true, (14701/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [76, 74, 15], ⟨347, true, (3213/10000)⟩⟩, ⟨.polynomial 31, [8, 74, 26], ⟨138, true, (168209/500000)⟩⟩, ⟨.polynomial 32, [7, 73, 13], ⟨139, true, (340477/1000000)⟩⟩, ⟨.polynomial 33, [77, 76, 15], ⟨378, true, (70763/250000)⟩⟩, ⟨.polynomial 35, [71, 10, 67], ⟨148, true, (322169/1000000)⟩⟩, ⟨.polynomial 36, [70, 18, 68], ⟨158, true, (165167/500000)⟩⟩, ⟨.polynomial 37, [20, 17, 68], ⟨169, true, (311697/1000000)⟩⟩, ⟨.polynomial 48, [11, 80, 95, 81, 24], ⟨36, true, (95549/1000000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (95549/1000000)⟩, ⟨169, true, (311697/1000000)⟩, ⟨158, true, (165167/500000)⟩, ⟨148, true, (322169/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨139, true, (340477/1000000)⟩, ⟨138, true, (168209/500000)⟩, ⟨347, true, (3213/10000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨36, true, (95549/1000000)⟩, ⟨169, true, (311697/1000000)⟩, ⟨158, true, (165167/500000)⟩, ⟨148, true, (322169/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨139, true, (340477/1000000)⟩, ⟨138, true, (168209/500000)⟩, ⟨347, true, (3213/10000)⟩, ⟨58, true, (387489/1000000)⟩, ⟨45, true, (311701/1000000)⟩, ⟨357, false, (28301/50000)⟩, ⟨67, true, (64257/500000)⟩, ⟨37, true, (8699/40000)⟩, ⟨137, true, (63627/500000)⟩, ⟨478, true, (136169/1000000)⟩, ⟨16, true, (67081/500000)⟩, ⟨567, true, (2171/20000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (72167/500000)⟩, ⟨389, true, (149277/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (725379/1000000)⟩, ⟨56, false, (29261/40000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (99993/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 28, 33, 38, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [52, 49, 51, 13, 22], ⟨136, true, (58887/500000)⟩⟩, ⟨.polynomial 40, [10, 42, 27, 45, 26], ⟨59, true, (62561/500000)⟩⟩, ⟨.polynomial 41, [47, 43, 46, 4, 27], ⟨589, true, (6433/50000)⟩⟩, ⟨.polynomial 4, [55, 44, 8, 49, 35], ⟨149, true, (30403/250000)⟩⟩, ⟨.polynomial 5, [56, 44, 10, 47, 33], ⟨137, true, (3977/31250)⟩⟩, ⟨.polynomial 42, [9, 3, 24, 65, 52, 13, 43], ⟨789, true, (56599/500000)⟩⟩, ⟨.polynomial 49, [58, 63, 9, 6, 56, 21, 36], ⟨46, true, (78117/500000)⟩⟩, ⟨.polynomial 43, [48, 68, 3, 67, 51, 66, 32], ⟨79, true, (93489/1000000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (93489/1000000)⟩, ⟨46, true, (78117/500000)⟩, ⟨789, true, (56599/500000)⟩, ⟨137, true, (3977/31250)⟩, ⟨149, true, (30403/250000)⟩, ⟨589, true, (6433/50000)⟩, ⟨59, true, (62561/500000)⟩, ⟨136, true, (58887/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [72, 48, 70, 12, 29, 22, 41], ⟨78, true, (151771/1000000)⟩⟩, ⟨.polynomial 50, [9, 66, 57], ⟨38, true, (281549/1000000)⟩⟩, ⟨.polynomial 15, [70, 1, 28], ⟨58, true, (77821/200000)⟩⟩, ⟨.polynomial 45, [22, 3, 50], ⟨69, true, (315003/1000000)⟩⟩, ⟨.polynomial 19, [11, 60, 32], ⟨138, true, (42073/125000)⟩⟩, ⟨.polynomial 47, [17, 23], ⟨358, true, (3161/25000)⟩⟩, ⟨.polynomial 22, [21, 48], ⟨357, true, (175161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [53, 0, 75, 27, 52, 46], ⟨378, false, (239311/500000)⟩⟩]
def state14 : List Endpoint := [⟨378, false, (239311/500000)⟩, ⟨357, true, (175161/1000000)⟩, ⟨358, true, (3161/25000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (315003/1000000)⟩, ⟨58, true, (77821/200000)⟩, ⟨38, true, (281549/1000000)⟩, ⟨78, true, (151771/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [53, 64, 73, 16, 25, 69, 61], ⟨456, true, (134217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 65, 74, 17, 78, 24, 31], ⟨467, true, (27619/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [55, 66, 75, 18, 77, 13, 58], ⟨167, true, (98667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 66, 11, 31, 8, 5, 16], ⟨578, true, (156119/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [44, 36, 31, 80, 78, 61, 21], ⟨179, true, (120803/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 60, 13, 32, 30, 4, 65], ⟨457, true, (126351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 73, 77, 78, 76, 7, 0], ⟨567, true, (27319/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [45, 5, 72, 74, 44, 85, 82], ⟨16, true, (67231/500000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (67231/500000)⟩, ⟨567, true, (27319/250000)⟩, ⟨457, true, (126351/1000000)⟩, ⟨179, true, (120803/1000000)⟩, ⟨578, true, (156119/1000000)⟩, ⟨167, true, (98667/1000000)⟩, ⟨467, true, (27619/200000)⟩, ⟨456, true, (134217/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨16, true, (67231/500000)⟩, ⟨567, true, (27319/250000)⟩, ⟨179, true, (120803/1000000)⟩, ⟨578, true, (156119/1000000)⟩, ⟨167, true, (98667/1000000)⟩, ⟨467, true, (27619/200000)⟩, ⟨378, false, (239311/500000)⟩, ⟨357, true, (175161/1000000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (315003/1000000)⟩, ⟨38, true, (281549/1000000)⟩, ⟨46, true, (78117/500000)⟩, ⟨789, true, (56599/500000)⟩, ⟨137, true, (3977/31250)⟩, ⟨148, true, (322169/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨37, true, (8699/40000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, false, (29261/40000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 14, 17, 18, 19, 27, 28, 36, 41, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 81, 82, 83, 84, 85, 86, 87] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [27, 36, 13, 7, 44, 39, 14], ⟨478, true, (138797/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [7, 18, 43, 44, 17, 11], ⟨36, true, (24241/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [26, 36, 1, 39, 48, 10], ⟨137, true, (25457/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [26, 37, 6, 39, 56, 21, 13], ⟨37, true, (108881/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [26, 16, 6, 38, 4, 51, 13], ⟨67, true, (32431/250000)⟩⟩, ⟨.polynomial 51, [3, 16, 50], ⟨34, true, (173099/500000)⟩⟩, ⟨.polynomial 26, [38, 2, 56], ⟨357, false, (565733/1000000)⟩⟩, ⟨.polynomial 52, [5, 54, 49], ⟨38, true, (70741/250000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (70741/250000)⟩, ⟨357, false, (565733/1000000)⟩, ⟨34, true, (173099/500000)⟩, ⟨67, true, (32431/250000)⟩, ⟨37, true, (108881/500000)⟩, ⟨137, true, (25457/200000)⟩, ⟨36, true, (24241/250000)⟩, ⟨478, true, (138797/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [53, 51, 13], ⟨347, true, (64819/200000)⟩⟩, ⟨.polynomial 32, [6, 50, 11], ⟨139, true, (10659/31250)⟩⟩, ⟨.polynomial 35, [47, 9, 44], ⟨148, true, (324797/1000000)⟩⟩, ⟨.polynomial 36, [47, 14, 45], ⟨158, true, (342119/1000000)⟩⟩, ⟨.polynomial 37, [16, 14, 45], ⟨169, true, (31247/100000)⟩⟩, ⟨.polynomial 48, [9, 55, 5, 56, 19], ⟨36, true, (48647/500000)⟩⟩, ⟨.polynomial 41, [53, 49, 52, 2, 35], ⟨589, true, (66121/500000)⟩⟩, ⟨.polynomial 4, [61, 50, 5, 55, 42], ⟨149, true, (60849/500000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (60849/500000)⟩, ⟨589, true, (66121/500000)⟩, ⟨36, true, (48647/500000)⟩, ⟨169, true, (31247/100000)⟩, ⟨158, true, (342119/1000000)⟩, ⟨148, true, (324797/1000000)⟩, ⟨139, true, (10659/31250)⟩, ⟨347, true, (64819/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [62, 63, 5, 2, 60, 16, 41], ⟨46, true, (7873/50000)⟩⟩, ⟨.polynomial 43, [52, 68, 1, 67, 55, 66, 38], ⟨79, true, (23379/250000)⟩⟩, ⟨.polynomial 12, [12, 52, 70, 33, 36, 17, 46], ⟨78, true, (38139/250000)⟩⟩, ⟨.polynomial 50, [5, 66, 61], ⟨38, true, (141647/500000)⟩⟩, ⟨.polynomial 15, [70, 1, 23], ⟨58, true, (16067/40000)⟩⟩, ⟨.polynomial 47, [36, 14], ⟨358, true, (3163/25000)⟩⟩, ⟨.polynomial 22, [13, 51], ⟨357, true, (35337/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [55, 0, 73, 19, 54, 49], ⟨378, false, (47859/100000)⟩⟩]
def state18 : List Endpoint := [⟨378, false, (47859/100000)⟩, ⟨357, true, (35337/200000)⟩, ⟨358, true, (3163/25000)⟩, ⟨58, true, (16067/40000)⟩, ⟨38, true, (141647/500000)⟩, ⟨78, true, (38139/250000)⟩, ⟨79, true, (23379/250000)⟩, ⟨46, true, (7873/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 66, 71, 10, 75, 15, 23], ⟨467, true, (69573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 66, 7, 21, 4, 3, 10], ⟨578, true, (39623/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [46, 27, 21, 76, 74, 61, 13], ⟨179, true, (120901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 2, 70, 72, 45, 79, 76], ⟨16, true, (67287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 64, 25, 5, 72, 67, 17], ⟨478, true, (5589/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [5, 46, 71, 72, 25, 9], ⟨36, true, (19473/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 64, 4, 66, 83, 48, 10], ⟨37, true, (108979/500000)⟩⟩, ⟨.polynomial 51, [1, 14, 76], ⟨34, true, (13913/40000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (13913/40000)⟩, ⟨37, true, (108979/500000)⟩, ⟨36, true, (19473/200000)⟩, ⟨478, true, (5589/40000)⟩, ⟨16, true, (67287/500000)⟩, ⟨179, true, (120901/1000000)⟩, ⟨578, true, (39623/250000)⟩, ⟨467, true, (69573/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨34, true, (13913/40000)⟩, ⟨37, true, (108979/500000)⟩, ⟨36, true, (19473/200000)⟩, ⟨478, true, (5589/40000)⟩, ⟨16, true, (67287/500000)⟩, ⟨179, true, (120901/1000000)⟩, ⟨578, true, (39623/250000)⟩, ⟨467, true, (69573/500000)⟩, ⟨378, false, (47859/100000)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 29, 47, 49, 50, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [22, 1, 38], ⟨357, false, (565537/1000000)⟩⟩, ⟨.polynomial 52, [3, 37, 32], ⟨38, true, (56673/200000)⟩⟩, ⟨.polynomial 29, [36, 34, 9], ⟨347, true, (162573/500000)⟩⟩, ⟨.polynomial 32, [12, 33, 8], ⟨139, true, (170593/500000)⟩⟩, ⟨.polynomial 35, [30, 7, 27], ⟨148, true, (13029/40000)⟩⟩, ⟨.polynomial 36, [30, 11, 28], ⟨158, true, (86123/250000)⟩⟩, ⟨.polynomial 48, [7, 37, 4, 38, 14], ⟨36, true, (97417/1000000)⟩⟩, ⟨.polynomial 41, [35, 31, 34, 1, 20], ⟨589, true, (132963/1000000)⟩⟩]
def state20 : List Endpoint := [⟨589, true, (132963/1000000)⟩, ⟨36, true, (97417/1000000)⟩, ⟨158, true, (86123/250000)⟩, ⟨148, true, (13029/40000)⟩, ⟨139, true, (170593/500000)⟩, ⟨347, true, (162573/500000)⟩, ⟨38, true, (56673/200000)⟩, ⟨357, false, (565537/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [43, 32, 4, 37, 25], ⟨149, true, (7607/62500)⟩⟩, ⟨.polynomial 49, [44, 45, 4, 2, 42, 13, 24], ⟨46, true, (4927/31250)⟩⟩, ⟨.polynomial 43, [34, 49, 1, 48, 37, 47, 23], ⟨79, true, (1169/12500)⟩⟩, ⟨.polynomial 12, [11, 34, 51, 21, 23, 14, 29], ⟨78, true, (152901/1000000)⟩⟩, ⟨.polynomial 50, [5, 48, 43], ⟨38, true, (283417/1000000)⟩⟩, ⟨.polynomial 15, [51, 1, 19], ⟨58, true, (404393/1000000)⟩⟩, ⟨.polynomial 47, [24, 13], ⟨358, true, (63287/500000)⟩⟩, ⟨.polynomial 22, [12, 34], ⟨357, true, (88629/500000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (88629/500000)⟩, ⟨358, true, (63287/500000)⟩, ⟨58, true, (404393/1000000)⟩, ⟨38, true, (283417/1000000)⟩, ⟨78, true, (152901/1000000)⟩, ⟨79, true, (1169/12500)⟩, ⟨46, true, (4927/31250)⟩, ⟨149, true, (7607/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [38, 0, 54, 17, 37, 32], ⟨378, false, (478569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [38, 48, 53, 10, 56, 14, 20], ⟨467, true, (139491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [38, 48, 7, 19, 4, 3, 10], ⟨578, true, (19877/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 44, 28, 3, 52, 47, 14], ⟨478, true, (28013/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [3, 31, 51, 52, 21, 7], ⟨36, true, (97431/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [35, 44, 2, 46, 62, 33, 8], ⟨37, true, (54493/250000)⟩⟩, ⟨.polynomial 51, [1, 12, 56], ⟨34, true, (69619/200000)⟩⟩, ⟨.polynomial 26, [45, 1, 61], ⟨357, false, (565523/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, false, (565523/1000000)⟩, ⟨34, true, (69619/200000)⟩, ⟨37, true, (54493/250000)⟩, ⟨36, true, (97431/1000000)⟩, ⟨478, true, (28013/200000)⟩, ⟨578, true, (19877/125000)⟩, ⟨467, true, (139491/1000000)⟩, ⟨378, false, (478569/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 52, [3, 60, 55], ⟨38, true, (283431/1000000)⟩⟩, ⟨.polynomial 29, [59, 57, 7], ⟨347, true, (325491/1000000)⟩⟩, ⟨.polynomial 35, [52, 6, 49], ⟨148, true, (65213/200000)⟩⟩, ⟨.polynomial 36, [52, 8, 50], ⟨158, true, (43127/125000)⟩⟩, ⟨.polynomial 48, [6, 59, 3, 60, 11], ⟨36, true, (97437/1000000)⟩⟩, ⟨.polynomial 41, [57, 53, 56, 1, 42], ⟨589, true, (66561/500000)⟩⟩, ⟨.polynomial 12, [7, 53, 70, 40, 42, 10, 48], ⟨78, true, (4781/31250)⟩⟩, ⟨.polynomial 50, [2, 67, 62], ⟨38, true, (283437/1000000)⟩⟩]
def state23 : List Endpoint := [⟨38, true, (283437/1000000)⟩, ⟨78, true, (4781/31250)⟩, ⟨589, true, (66561/500000)⟩, ⟨36, true, (97437/1000000)⟩, ⟨158, true, (43127/125000)⟩, ⟨148, true, (65213/200000)⟩, ⟨347, true, (325491/1000000)⟩, ⟨38, true, (283431/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨38, true, (283437/1000000)⟩, ⟨78, true, (4781/31250)⟩, ⟨589, true, (66561/500000)⟩, ⟨36, true, (97437/1000000)⟩, ⟨148, true, (65213/200000)⟩, ⟨347, true, (325491/1000000)⟩, ⟨357, false, (565523/1000000)⟩, ⟨37, true, (54493/250000)⟩, ⟨478, true, (28013/200000)⟩, ⟨578, true, (19877/125000)⟩, ⟨79, true, (1169/12500)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨358, false, (58426137/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 8, 10, 12, 13, 21, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 57, 58, 60, 62, 63, 64, 65, 66, 68, 70, 71, 73] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [33, 1, 9], ⟨58, true, (25313/62500)⟩⟩, ⟨.polynomial 47, [13, 7], ⟨358, true, (63289/500000)⟩⟩, ⟨.polynomial 22, [7, 21], ⟨357, true, (88723/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [25, 0, 36, 10, 24, 20], ⟨378, false, (478567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [25, 32, 36, 7, 38, 9, 12], ⟨467, true, (17451/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [25, 32, 15, 12, 4, 3, 7], ⟨578, true, (19891/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [24, 30, 17, 3, 36, 32, 10], ⟨478, true, (140183/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [3, 20, 35, 36, 14, 7], ⟨36, true, (48719/500000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (48719/500000)⟩, ⟨478, true, (140183/1000000)⟩, ⟨578, true, (19891/125000)⟩, ⟨467, true, (17451/125000)⟩, ⟨378, false, (478567/1000000)⟩, ⟨357, true, (88723/500000)⟩, ⟨358, true, (63289/500000)⟩, ⟨58, true, (25313/62500)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [24, 31, 2, 32, 43, 22, 8], ⟨37, true, (108987/500000)⟩⟩, ⟨.polynomial 52, [1, 41, 37], ⟨38, true, (141719/500000)⟩⟩, ⟨.polynomial 29, [41, 39, 5], ⟨347, true, (40701/125000)⟩⟩, ⟨.polynomial 35, [36, 4, 34], ⟨148, true, (326183/1000000)⟩⟩, ⟨.polynomial 48, [3, 40, 2, 41, 8], ⟨36, true, (97439/1000000)⟩⟩, ⟨.polynomial 22, [2, 32], ⟨357, true, (177509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [35, 42, 46, 1, 48, 3, 7], ⟨467, true, (2182/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 39, 26, 1, 45, 41, 3], ⟨478, true, (2191/15625)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (2191/15625)⟩, ⟨467, true, (2182/15625)⟩, ⟨357, true, (177509/1000000)⟩, ⟨36, true, (97439/1000000)⟩, ⟨148, true, (326183/1000000)⟩, ⟨347, true, (40701/125000)⟩, ⟨38, true, (141719/500000)⟩, ⟨37, true, (108987/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (2191/15625)⟩, ⟨467, true, (2182/15625)⟩, ⟨36, true, (97439/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨38, false, (3092567431621/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 27, 31, 34, 35, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 50] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [15, 13, 1], ⟨347, true, (20353/62500)⟩⟩, ⟨.polynomial 35, [11, 1, 9], ⟨148, true, (20389/62500)⟩⟩, ⟨.polynomial 22, [1, 8], ⟨357, true, (177531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [10, 15, 19, 5, 20, 2, 3], ⟨467, true, (69831/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [9, 13, 7, 1, 18, 15, 2], ⟨478, true, (70119/500000)⟩⟩, ⟨.polynomial 29, [20, 18, 1], ⟨347, true, (162831/500000)⟩⟩, ⟨.polynomial 35, [16, 1, 14], ⟨148, true, (163119/500000)⟩⟩, ⟨.polynomial 22, [1, 13], ⟨357, true, (177539/1000000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (177539/1000000)⟩, ⟨148, true, (163119/500000)⟩, ⟨347, true, (162831/500000)⟩, ⟨478, true, (70119/500000)⟩, ⟨467, true, (69831/500000)⟩, ⟨357, true, (177531/1000000)⟩, ⟨148, true, (20389/62500)⟩, ⟨347, true, (20353/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [15, 20, 24, 10, 25, 2, 3], ⟨467, true, (139667/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [14, 18, 12, 1, 23, 20, 2], ⟨478, true, (140243/1000000)⟩⟩, ⟨.polynomial 29, [25, 23, 1], ⟨347, true, (325667/1000000)⟩⟩, ⟨.polynomial 35, [21, 1, 19], ⟨148, true, (326243/1000000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (326243/1000000)⟩, ⟨347, true, (325667/1000000)⟩, ⟨478, true, (140243/1000000)⟩, ⟨467, true, (139667/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-326243/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-325667/1000000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]
def factor7 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation8
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation8
def factor8 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation9
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation9
def factor9 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨148, true, (326243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((326243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (325667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((325667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation8.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation8.rel.index facts true).getD [] = (CoordinateRelation8.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation8.rel.terms) hs (by decide +kernel) hr
    unfold factor8
    norm_num [CoordinateRelation8.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation9.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation9.rel.index facts true).getD [] = (CoordinateRelation9.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation9.rel.terms) hs (by decide +kernel) hr
    unfold factor9
    norm_num [CoordinateRelation9.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((535621/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((418909/1000000),(3361/4000)), ((31/251),(247801/500000)), ((31/251),(30767/50000)), ((97243/250000),(156699/200000)), ((713909/1000000),1), ((31/251),(137563/250000)), ((31/251),(31657/55000)), ((713909/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((267493/500000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((208987/500000),(84043/100000)), ((31/251),(496101/1000000)), ((31/251),(30767/50000)), ((193917/500000),(156699/200000)), ((356487/500000),1), ((31/251),(137563/250000)), ((31/251),(31657/55000)), ((356487/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(137563/250000)⟩, ⟨1,3,true,(267687/500000)⟩, ⟨2,6,false,(84043/100000)⟩, ⟨3,8,false,(30767/50000)⟩, ⟨4,7,false,(496101/1000000)⟩, ⟨5,5,true,(267687/500000)⟩, ⟨6,2,true,(267493/500000)⟩, ⟨7,4,true,(267687/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((267493/500000),(220/251)), ((535621/1000000),(220/251)), ((267687/500000),(220/251)), ((535621/1000000),(220/251)), ((418431/1000000),(168059/200000)), ((31/251),(247891/500000)), ((31/251),(30767/50000)), ((194247/500000),(156699/200000)), ((713431/1000000),1), ((31/251),(137563/250000)), ((31/251),(31657/55000)), ((713431/1000000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(418431/1000000)⟩, ⟨9,9,true,(194247/500000)⟩, ⟨10,10,true,(713431/1000000)⟩, ⟨10,13,true,(713431/1000000)⟩, ⟨1,3,true,(535621/1000000)⟩, ⟨2,6,false,(168059/200000)⟩, ⟨4,7,false,(247891/500000)⟩, ⟨5,5,true,(535621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((267687/500000),(220/251)), ((535779/1000000),(220/251)), ((535621/1000000),(220/251)), ((535621/1000000),(220/251)), ((418723/1000000),(3361/4000)), ((31/251),(247891/500000)), ((31/251),(30767/50000)), ((194393/500000),(156699/200000)), ((713723/1000000),1), ((31/251),(137563/250000)), ((31/251),(31657/55000)), ((713723/1000000),1)]
def cutGroup2 : List Cut := [⟨6,2,true,(267687/500000)⟩, ⟨7,4,true,(535621/1000000)⟩, ⟨8,6,true,(418723/1000000)⟩, ⟨9,9,true,(194393/500000)⟩, ⟨10,10,true,(713723/1000000)⟩, ⟨10,13,true,(713723/1000000)⟩, ⟨1,3,true,(535779/1000000)⟩, ⟨2,6,false,(3361/4000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨4,7,false,(247801/500000)⟩, ⟨5,5,true,(535779/1000000)⟩, ⟨6,2,true,(535621/1000000)⟩, ⟨7,4,true,(535779/1000000)⟩, ⟨8,6,true,(418909/1000000)⟩, ⟨9,9,true,(97243/250000)⟩, ⟨10,10,true,(713909/1000000)⟩, ⟨10,13,true,(713909/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  exact coordinate_bounds p hbox hs hstate27


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((6383059/69025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-91536632278041/2761000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((17750128/196878125))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3267799/251000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2571646246783/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((9957192803/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5005892847/110000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((156466901037/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨149, false, (464221/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (464221/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52013332999/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (267852826541/500000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134445769/251000000)⟩, ⟨34, true, (86426344423509/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (52012103601/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52012103601/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((464221/1000000))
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
    cap_seed hs (4,5,1) true (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464221/1000000))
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
    cap_seed hs (3,5,8) false (116554231/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((116554231/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52013332999/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52013332999/63001000000))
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
    cap_seed hs (3,4,5) true (232147173459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((232147173459/500000000000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164557305652909/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164557305652909/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1545540248003/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1545540248003/2750000000000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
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
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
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
    floor_seed hs (3,5,1) true (267852826541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267852826541/500000000000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (134445769/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-134445769/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (86426344423509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86426344423509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 9 5 1 7 8
def clause : Clause := [[(-1,[157, 389]), (-1,[178, 359]), (1,[578, 139]), (-1,[158, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 57, 74, 59, 22], ⟨123, true, (54909/500000)⟩⟩, ⟨.polynomial 1, [54, 44, 53, 47, 10], ⟨136, true, (27401/250000)⟩⟩, ⟨.polynomial 2, [56, 33, 50, 39, 6], ⟨359, true, (132063/1000000)⟩⟩, ⟨.polynomial 3, [77, 56, 71, 2, 15], ⟨13, true, (108593/1000000)⟩⟩, ⟨.polynomial 4, [0, 39, 72, 51, 14], ⟨18, true, (7711/62500)⟩⟩, ⟨.polynomial 5, [58, 36, 51, 44, 13], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [59, 32, 53, 42, 9], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [72, 57, 68, 60, 2, 59, 28], ⟨168, true, (12609/125000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (12609/125000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨18, true, (7711/62500)⟩, ⟨13, true, (108593/1000000)⟩, ⟨359, true, (132063/1000000)⟩, ⟨136, true, (27401/250000)⟩, ⟨123, true, (54909/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 48, 34, 57, 43, 49, 13], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 9, [42, 49, 35, 6, 41, 50, 14], ⟨578, true, (5813/62500)⟩⟩, ⟨.polynomial 10, [52, 4, 50, 46, 51, 45, 20], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 11, [63, 35, 54, 46, 60, 3, 17], ⟨469, true, (28999/250000)⟩⟩, ⟨.polynomial 12, [66, 73, 81, 56, 84, 46, 33], ⟨568, true, (103949/1000000)⟩⟩, ⟨.polynomial 13, [66, 74, 81, 57, 9, 47, 34], ⟨168, true, (119843/1000000)⟩⟩, ⟨.polynomial 14, [87, 40, 82, 56, 10, 5, 24], ⟨78, true, (139321/1000000)⟩⟩, ⟨.polynomial 15, [69, 40, 54, 56, 68, 44, 23], ⟨479, true, (19969/200000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (19969/200000)⟩, ⟨78, true, (139321/1000000)⟩, ⟨168, true, (119843/1000000)⟩, ⟨568, true, (103949/1000000)⟩, ⟨469, true, (28999/250000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨578, true, (5813/62500)⟩, ⟨478, true, (112813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 76, 0], ⟨49, true, (57169/200000)⟩⟩, ⟨.polynomial 17, [83, 2, 7], ⟨58, true, (325329/1000000)⟩⟩, ⟨.polynomial 18, [3, 78, 7], ⟨89, true, (8187/25000)⟩⟩, ⟨.polynomial 19, [29, 12, 55], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 20, [72, 63, 8], ⟨349, true, (75499/250000)⟩⟩, ⟨.polynomial 21, [19, 65, 7], ⟨138, true, (322447/1000000)⟩⟩, ⟨.polynomial 22, [58, 13, 48], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 23, [56, 13, 49], ⟨158, true, (8719/31250)⟩⟩]
def state2 : List Endpoint := [⟨158, true, (8719/31250)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (322447/1000000)⟩, ⟨349, true, (75499/250000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (8187/25000)⟩, ⟨58, true, (325329/1000000)⟩, ⟨49, true, (57169/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [92, 41], ⟨15, true, (50099/500000)⟩⟩, ⟨.polynomial 25, [76, 36], ⟨357, true, (76187/500000)⟩⟩, ⟨.polynomial 26, [3, 26], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 27, [86], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 28, [81], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, false⟩, [48, 73, 90, 100, 49, 44], ⟨56, false, (11429/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [49, 74, 91, 101, 48, 44], ⟨69, false, (362653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [50, 75, 92, 102, 100, 85, 69], ⟨456, true, (64413/500000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (64413/500000)⟩, ⟨69, false, (362653/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (76187/500000)⟩, ⟨15, true, (50099/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 76, 93, 103, 99, 83, 23], ⟨467, true, (127057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [52, 77, 94, 104, 16, 12, 6], ⟨469, true, (162349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 78, 95, 105, 98, 27, 60], ⟨167, true, (12187/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [54, 79, 96, 106, 16, 75], ⟨689, true, (100357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [52, 72, 100, 103, 97, 70, 22], ⟨678, true, (19263/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 67, 99, 103, 100, 68, 64], ⟨179, true, (14581/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 61, 98, 100, 107, 6, 75], ⟨457, true, (60721/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 62, 99, 101, 21, 26, 67], ⟨578, true, (124193/1000000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (124193/1000000)⟩, ⟨457, true, (60721/500000)⟩, ⟨179, true, (14581/125000)⟩, ⟨678, true, (19263/200000)⟩, ⟨689, true, (100357/1000000)⟩, ⟨167, true, (12187/125000)⟩, ⟨469, true, (162349/1000000)⟩, ⟨467, true, (127057/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (124193/1000000)⟩, ⟨457, true, (60721/500000)⟩, ⟨179, true, (14581/125000)⟩, ⟨678, true, (19263/200000)⟩, ⟨689, true, (100357/1000000)⟩, ⟨167, true, (12187/125000)⟩, ⟨469, true, (162349/1000000)⟩, ⟨467, true, (127057/1000000)⟩, ⟨69, false, (362653/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (76187/500000)⟩, ⟨15, true, (50099/500000)⟩, ⟨158, true, (8719/31250)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (322447/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨78, true, (139321/1000000)⟩, ⟨168, true, (119843/1000000)⟩, ⟨568, true, (103949/1000000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (108593/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨149, false, (464221/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52013332999/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134445769/251000000)⟩, ⟨34, true, (86426344423509/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 25, 26, 27, 29, 33, 34, 36, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 58, 59, 60, 61, 63, 66, 68, 71, 73, 74, 76, 77, 78, 79, 81, 83, 84, 85, 90, 92, 93, 94, 95, 96, 98, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 58, 62, 63, 76, 73, 70], ⟨56, true, (315163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 59, 63, 64, 62, 13, 2], ⟨567, true, (52687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 9, 58, 60, 26, 71, 68], ⟨16, true, (7629/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [20, 10, 59, 61, 62, 25], ⟨136, true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [37, 10, 58, 62, 33, 31], ⟨169, false, (293421/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 52, 27, 17, 62, 56, 20], ⟨478, true, (128779/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [34, 50, 0, 55, 40, 63], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [35, 51, 1, 56, 66, 23], ⟨137, true, (125539/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, true, (125539/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (128779/1000000)⟩, ⟨169, false, (293421/500000)⟩, ⟨136, true, (114149/1000000)⟩, ⟨16, true, (7629/62500)⟩, ⟨567, true, (52687/500000)⟩, ⟨56, true, (315163/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 52, 8, 55, 81, 32, 79], ⟨37, true, (35179/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [35, 53, 9, 56, 8, 6, 73], ⟨67, true, (61199/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [5, 53, 12, 15, 24, 30, 55], ⟨578, true, (62327/500000)⟩⟩, ⟨.polynomial 29, [52, 2, 78], ⟨357, false, (1519/2500)⟩⟩, ⟨.polynomial 30, [80, 79, 13], ⟨45, true, (153721/500000)⟩⟩, ⟨.polynomial 31, [80, 31, 2], ⟨58, true, (14279/40000)⟩⟩, ⟨.polynomial 32, [72, 70, 21], ⟨347, true, (313057/1000000)⟩⟩, ⟨.polynomial 33, [73, 69, 21], ⟨349, true, (348349/1000000)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (348349/1000000)⟩, ⟨347, true, (313057/1000000)⟩, ⟨58, true, (14279/40000)⟩, ⟨45, true, (153721/500000)⟩, ⟨357, false, (1519/2500)⟩, ⟨578, true, (62327/500000)⟩, ⟨67, true, (61199/500000)⟩, ⟨37, true, (35179/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [12, 71, 35], ⟨138, true, (20437/62500)⟩⟩, ⟨.polynomial 35, [9, 70, 19], ⟨139, true, (335187/1000000)⟩⟩, ⟨.polynomial 36, [74, 73, 21], ⟨378, true, (56463/200000)⟩⟩, ⟨.polynomial 37, [74, 73, 23], ⟨389, true, (286357/1000000)⟩⟩, ⟨.polynomial 38, [69, 14, 64], ⟨148, true, (314779/1000000)⟩⟩, ⟨.polynomial 39, [68, 10, 65], ⟨158, true, (155327/500000)⟩⟩, ⟨.polynomial 40, [27, 24, 65], ⟨169, true, (38393/125000)⟩⟩, ⟨.polynomial 41, [67, 25, 44], ⟨189, true, (304807/1000000)⟩⟩]
def state7 : List Endpoint := [⟨189, true, (304807/1000000)⟩, ⟨169, true, (38393/125000)⟩, ⟨158, true, (155327/500000)⟩, ⟨148, true, (314779/1000000)⟩, ⟨389, true, (286357/1000000)⟩, ⟨378, true, (56463/200000)⟩, ⟨139, true, (335187/1000000)⟩, ⟨138, true, (20437/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [83, 80, 82, 16, 17], ⟨136, true, (14691/125000)⟩⟩, ⟨.polynomial 43, [76, 48, 75, 4, 35], ⟨489, true, (32499/250000)⟩⟩, ⟨.polynomial 44, [13, 72, 39, 76, 36], ⟨59, true, (12389/100000)⟩⟩, ⟨.polynomial 45, [78, 73, 77, 5, 37], ⟨589, true, (122679/1000000)⟩⟩, ⟨.polynomial 3, [103, 87, 97, 39, 64], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 5, [88, 75, 11, 81, 61], ⟨149, true, (120867/1000000)⟩⟩, ⟨.polynomial 6, [89, 74, 13, 79, 58], ⟨137, true, (1261/10000)⟩⟩, ⟨.polynomial 46, [16, 4, 84, 18, 15, 98, 72], ⟨479, true, (14229/125000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (14229/125000)⟩, ⟨137, true, (1261/10000)⟩, ⟨149, true, (120867/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (122679/1000000)⟩, ⟨59, true, (12389/100000)⟩, ⟨489, true, (32499/250000)⟩, ⟨136, true, (14691/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (14229/125000)⟩, ⟨137, true, (1261/10000)⟩, ⟨149, true, (120867/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (122679/1000000)⟩, ⟨59, true, (12389/100000)⟩, ⟨489, true, (32499/250000)⟩, ⟨136, true, (14691/125000)⟩, ⟨189, true, (304807/1000000)⟩, ⟨169, true, (38393/125000)⟩, ⟨148, true, (314779/1000000)⟩, ⟨389, true, (286357/1000000)⟩, ⟨378, true, (56463/200000)⟩, ⟨349, true, (348349/1000000)⟩, ⟨347, true, (313057/1000000)⟩, ⟨58, true, (14279/40000)⟩, ⟨45, true, (153721/500000)⟩, ⟨357, false, (1519/2500)⟩, ⟨578, true, (62327/500000)⟩, ⟨67, true, (61199/500000)⟩, ⟨37, true, (35179/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (128779/1000000)⟩, ⟨567, true, (52687/500000)⟩, ⟨69, false, (362653/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (50099/500000)⟩, ⟨168, true, (119843/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134445769/251000000)⟩, ⟨34, true, (86426344423509/251000000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 40, 41, 42, 45, 51, 57, 58, 60, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [12, 5, 11, 66, 52, 15, 41], ⟨789, true, (27041/250000)⟩⟩, ⟨.polynomial 48, [46, 68, 3, 67, 50, 66, 27], ⟨79, true, (93263/1000000)⟩⟩, ⟨.polynomial 49, [30, 15, 10, 59, 11, 58, 37], ⟨689, true, (1407/12500)⟩⟩, ⟨.polynomial 13, [61, 66, 71, 57, 6, 50, 45], ⟨168, true, (12581/100000)⟩⟩, ⟨.polynomial 14, [76, 48, 72, 16, 7, 26, 39], ⟨78, true, (75133/500000)⟩⟩, ⟨.polynomial 16, [72, 3, 5], ⟨49, true, (60019/200000)⟩⟩, ⟨.polynomial 17, [72, 1, 24], ⟨58, true, (4599/12500)⟩⟩, ⟨.polynomial 50, [26, 5, 50], ⟨69, true, (308661/1000000)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (308661/1000000)⟩, ⟨58, true, (4599/12500)⟩, ⟨49, true, (60019/200000)⟩, ⟨78, true, (75133/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨689, true, (1407/12500)⟩, ⟨79, true, (93263/1000000)⟩, ⟨789, true, (27041/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [15, 62, 4], ⟨138, true, (168169/500000)⟩⟩, ⟨.polynomial 51, [63, 62, 6], ⟨389, true, (933/3125)⟩⟩, ⟨.polynomial 52, [22, 27], ⟨358, true, (114637/1000000)⟩⟩, ⟨.polynomial 25, [25, 47], ⟨357, true, (85487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [53, 0, 78, 32, 52, 45], ⟨378, false, (96557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [53, 67, 76, 83, 29, 72, 63], ⟨456, true, (133533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 68, 77, 84, 81, 28, 36], ⟨467, true, (67667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 69, 78, 85, 9, 28, 21], ⟨469, true, (7771/40000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (7771/40000)⟩, ⟨467, true, (67667/500000)⟩, ⟨456, true, (133533/1000000)⟩, ⟨378, false, (96557/200000)⟩, ⟨357, true, (85487/500000)⟩, ⟨358, true, (114637/1000000)⟩, ⟨389, true, (933/3125)⟩, ⟨138, true, (168169/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 70, 79, 86, 81, 17, 60], ⟨167, true, (98477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [56, 69, 15, 37, 10, 6, 21], ⟨578, true, (72193/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [56, 66, 83, 85, 81, 65, 14], ⟨678, true, (24263/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [44, 42, 38, 85, 83, 64, 28], ⟨179, true, (120227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 63, 18, 39, 36, 6, 69], ⟨457, true, (31427/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 78, 82, 83, 81, 9, 0], ⟨567, true, (27149/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [43, 7, 77, 79, 25, 90, 87], ⟨16, true, (67083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [44, 8, 78, 80, 81, 24], ⟨136, true, (14701/125000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (14701/125000)⟩, ⟨16, true, (67083/500000)⟩, ⟨567, true, (27149/250000)⟩, ⟨457, true, (31427/250000)⟩, ⟨179, true, (120227/1000000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (72193/500000)⟩, ⟨167, true, (98477/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 70, 25, 12, 80, 74, 34], ⟨478, true, (136261/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [56, 69, 0, 73, 83, 16], ⟨137, true, (63627/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 70, 8, 72, 97, 29, 95], ⟨37, true, (43523/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [56, 26, 7, 71, 4, 90, 19], ⟨67, true, (3213/25000)⟩⟩, ⟨.polynomial 29, [69, 1, 94], ⟨357, false, (14147/25000)⟩⟩, ⟨.polynomial 30, [96, 95, 8], ⟨45, true, (77927/250000)⟩⟩, ⟨.polynomial 31, [96, 25, 12], ⟨58, true, (96913/250000)⟩⟩, ⟨.polynomial 32, [88, 86, 16], ⟨347, true, (160667/500000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (160667/500000)⟩, ⟨58, true, (96913/250000)⟩, ⟨45, true, (77927/250000)⟩, ⟨357, false, (14147/25000)⟩, ⟨67, true, (3213/25000)⟩, ⟨37, true, (43523/200000)⟩, ⟨137, true, (63627/500000)⟩, ⟨478, true, (136261/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨347, true, (160667/500000)⟩, ⟨58, true, (96913/250000)⟩, ⟨45, true, (77927/250000)⟩, ⟨357, false, (14147/25000)⟩, ⟨67, true, (3213/25000)⟩, ⟨37, true, (43523/200000)⟩, ⟨137, true, (63627/500000)⟩, ⟨478, true, (136261/1000000)⟩, ⟨136, true, (14701/125000)⟩, ⟨16, true, (67083/500000)⟩, ⟨567, true, (27149/250000)⟩, ⟨179, true, (120227/1000000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (72193/500000)⟩, ⟨167, true, (98477/1000000)⟩, ⟨469, true, (7771/40000)⟩, ⟨378, false, (96557/200000)⟩, ⟨389, true, (933/3125)⟩, ⟨168, true, (12581/100000)⟩, ⟨789, true, (27041/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (362653/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (50099/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (134445769/251000000)⟩, ⟨34, true, (86426344423509/251000000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 22, 28, 31, 35, 53, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [51, 47, 15], ⟨349, true, (15211/40000)⟩⟩, ⟨.polynomial 34, [9, 49, 19], ⟨138, true, (168209/500000)⟩⟩, ⟨.polynomial 35, [8, 48, 13], ⟨139, true, (340481/1000000)⟩⟩, ⟨.polynomial 36, [52, 51, 15], ⟨378, true, (70763/250000)⟩⟩, ⟨.polynomial 38, [46, 11, 43], ⟨148, true, (322261/1000000)⟩⟩, ⟨.polynomial 39, [46, 18, 44], ⟨158, true, (165193/500000)⟩⟩, ⟨.polynomial 40, [20, 17, 44], ⟨169, true, (38963/125000)⟩⟩, ⟨.polynomial 41, [46, 18, 26], ⟨189, true, (321391/1000000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (321391/1000000)⟩, ⟨169, true, (38963/125000)⟩, ⟨158, true, (165193/500000)⟩, ⟨148, true, (322261/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨139, true, (340481/1000000)⟩, ⟨138, true, (168209/500000)⟩, ⟨349, true, (15211/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 53, [13, 56, 71, 57, 24], ⟨36, true, (5979/62500)⟩⟩, ⟨.polynomial 42, [61, 58, 60, 15, 30], ⟨136, true, (58887/500000)⟩⟩, ⟨.polynomial 44, [12, 50, 35, 53, 34], ⟨59, true, (125187/1000000)⟩⟩, ⟨.polynomial 45, [55, 51, 54, 5, 35], ⟨589, true, (32169/250000)⟩⟩, ⟨.polynomial 5, [64, 52, 9, 57, 43], ⟨149, true, (121613/1000000)⟩⟩, ⟨.polynomial 6, [65, 52, 11, 55, 41], ⟨137, true, (3977/31250)⟩⟩, ⟨.polynomial 47, [10, 3, 31, 74, 60, 15, 51], ⟨789, true, (113237/1000000)⟩⟩, ⟨.polynomial 54, [67, 72, 10, 6, 65, 24, 44], ⟨46, true, (156301/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (156301/1000000)⟩, ⟨789, true, (113237/1000000)⟩, ⟨137, true, (3977/31250)⟩, ⟨149, true, (121613/1000000)⟩, ⟨589, true, (32169/250000)⟩, ⟨59, true, (125187/1000000)⟩, ⟨136, true, (58887/500000)⟩, ⟨36, true, (5979/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [56, 77, 3, 76, 59, 75, 40], ⟨79, true, (9349/100000)⟩⟩, ⟨.polynomial 49, [35, 16, 9, 68, 10, 67, 49], ⟨689, true, (60879/500000)⟩⟩, ⟨.polynomial 14, [83, 57, 80, 14, 38, 25, 50], ⟨78, true, (9493/62500)⟩⟩, ⟨.polynomial 55, [10, 76, 67], ⟨38, true, (4401/15625)⟩⟩, ⟨.polynomial 17, [80, 1, 33], ⟨58, true, (194637/500000)⟩⟩, ⟨.polynomial 50, [25, 4, 59], ⟨69, true, (31501/100000)⟩⟩, ⟨.polynomial 21, [12, 70, 40], ⟨138, true, (42073/125000)⟩⟩, ⟨.polynomial 51, [71, 70, 5], ⟨389, true, (153879/500000)⟩⟩]
def state15 : List Endpoint := [⟨389, true, (153879/500000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (31501/100000)⟩, ⟨58, true, (194637/500000)⟩, ⟨38, true, (4401/15625)⟩, ⟨78, true, (9493/62500)⟩, ⟨689, true, (60879/500000)⟩, ⟨79, true, (9349/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 52, [20, 27], ⟨358, true, (126479/1000000)⟩⟩, ⟨.polynomial 25, [25, 58], ⟨357, true, (87747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [63, 0, 86, 31, 62, 56], ⟨378, false, (478137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [63, 75, 84, 18, 29, 80, 71], ⟨456, true, (67119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 76, 85, 19, 89, 28, 35], ⟨467, true, (138147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 77, 86, 20, 88, 15, 68], ⟨167, true, (98669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 76, 13, 35, 9, 5, 18], ⟨578, true, (156167/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [54, 41, 35, 91, 89, 71, 24], ⟨179, true, (60403/500000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (60403/500000)⟩, ⟨578, true, (156167/1000000)⟩, ⟨167, true, (98669/1000000)⟩, ⟨467, true, (138147/1000000)⟩, ⟨456, true, (67119/500000)⟩, ⟨378, false, (478137/1000000)⟩, ⟨357, true, (87747/500000)⟩, ⟨358, true, (126479/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨179, true, (60403/500000)⟩, ⟨578, true, (156167/1000000)⟩, ⟨167, true, (98669/1000000)⟩, ⟨467, true, (138147/1000000)⟩, ⟨456, true, (67119/500000)⟩, ⟨378, false, (478137/1000000)⟩, ⟨357, true, (87747/500000)⟩, ⟨389, true, (153879/500000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (31501/100000)⟩, ⟨38, true, (4401/15625)⟩, ⟨78, true, (9493/62500)⟩, ⟨79, true, (9349/100000)⟩, ⟨46, true, (156301/1000000)⟩, ⟨789, true, (113237/1000000)⟩, ⟨137, true, (3977/31250)⟩, ⟨148, true, (322261/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨45, true, (77927/250000)⟩, ⟨67, true, (3213/25000)⟩, ⟨37, true, (43523/200000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (362653/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (50099/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134445769/251000000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 18, 27, 28, 34, 36, 37, 44, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [24, 40, 12, 19, 18, 4, 45], ⟨457, true, (63179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [37, 53, 57, 58, 56, 7, 0], ⟨567, true, (27331/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 5, 52, 54, 24, 65, 62], ⟨16, true, (134467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 46, 18, 9, 54, 49, 19], ⟨478, true, (138903/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [9, 25, 53, 54, 24, 14], ⟨36, true, (12139/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [35, 46, 1, 49, 58, 13], ⟨137, true, (25457/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [35, 47, 7, 49, 70, 28, 16], ⟨37, true, (43583/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [35, 21, 7, 48, 4, 65, 16], ⟨67, true, (2027/15625)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (2027/15625)⟩, ⟨37, true, (43583/200000)⟩, ⟨137, true, (25457/200000)⟩, ⟨36, true, (12139/125000)⟩, ⟨478, true, (138903/1000000)⟩, ⟨16, true, (134467/1000000)⟩, ⟨567, true, (27331/250000)⟩, ⟨457, true, (63179/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [3, 21, 60], ⟨34, true, (346413/1000000)⟩⟩, ⟨.polynomial 29, [48, 2, 70], ⟨357, false, (28279/50000)⟩⟩, ⟨.polynomial 57, [5, 68, 59], ⟨38, true, (35389/125000)⟩⟩, ⟨.polynomial 30, [73, 72, 10], ⟨45, true, (156179/500000)⟩⟩, ⟨.polynomial 31, [73, 23, 13], ⟨58, true, (80211/200000)⟩⟩, ⟨.polynomial 32, [65, 63, 16], ⟨347, true, (324147/1000000)⟩⟩, ⟨.polynomial 35, [8, 62, 14], ⟨139, true, (341091/1000000)⟩⟩, ⟨.polynomial 38, [59, 11, 56], ⟨148, true, (324903/1000000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (324903/1000000)⟩, ⟨139, true, (341091/1000000)⟩, ⟨347, true, (324147/1000000)⟩, ⟨58, true, (80211/200000)⟩, ⟨45, true, (156179/500000)⟩, ⟨38, true, (35389/125000)⟩, ⟨357, false, (28279/50000)⟩, ⟨34, true, (346413/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [59, 17, 57], ⟨158, true, (342167/1000000)⟩⟩, ⟨.polynomial 40, [19, 17, 57], ⟨169, true, (12499/40000)⟩⟩, ⟨.polynomial 53, [11, 67, 7, 68, 23], ⟨36, true, (24363/250000)⟩⟩, ⟨.polynomial 44, [7, 61, 46, 64, 45], ⟨59, true, (15673/125000)⟩⟩, ⟨.polynomial 45, [66, 62, 65, 3, 46], ⟨589, true, (4133/31250)⟩⟩, ⟨.polynomial 5, [74, 63, 6, 68, 54], ⟨149, true, (121699/1000000)⟩⟩, ⟨.polynomial 47, [39, 2, 29, 83, 70, 9, 61], ⟨789, true, (115699/1000000)⟩⟩, ⟨.polynomial 54, [76, 81, 7, 4, 74, 20, 54], ⟨46, true, (3151/20000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (3151/20000)⟩, ⟨789, true, (115699/1000000)⟩, ⟨149, true, (121699/1000000)⟩, ⟨589, true, (4133/31250)⟩, ⟨59, true, (15673/125000)⟩, ⟨36, true, (24363/250000)⟩, ⟨169, true, (12499/40000)⟩, ⟨158, true, (342167/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [66, 86, 2, 85, 69, 84, 50], ⟨79, true, (23379/250000)⟩⟩, ⟨.polynomial 14, [16, 66, 88, 42, 47, 21, 59], ⟨78, true, (152599/1000000)⟩⟩, ⟨.polynomial 55, [7, 84, 75], ⟨38, true, (70863/250000)⟩⟩, ⟨.polynomial 17, [88, 1, 28], ⟨58, true, (200883/500000)⟩⟩, ⟨.polynomial 50, [20, 3, 68], ⟨69, true, (79061/250000)⟩⟩, ⟨.polynomial 52, [46, 19], ⟨358, true, (63281/500000)⟩⟩, ⟨.polynomial 25, [16, 65], ⟨357, true, (177031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [70, 0, 92, 24, 69, 63], ⟨378, false, (59763/125000)⟩⟩]
def state20 : List Endpoint := [⟨378, false, (59763/125000)⟩, ⟨357, true, (177031/1000000)⟩, ⟨358, true, (63281/500000)⟩, ⟨69, true, (79061/250000)⟩, ⟨58, true, (200883/500000)⟩, ⟨38, true, (70863/250000)⟩, ⟨78, true, (152599/1000000)⟩, ⟨79, true, (23379/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨378, false, (59763/125000)⟩, ⟨357, true, (177031/1000000)⟩, ⟨358, true, (63281/500000)⟩, ⟨69, true, (79061/250000)⟩, ⟨58, true, (200883/500000)⟩, ⟨38, true, (70863/250000)⟩, ⟨79, true, (23379/250000)⟩, ⟨46, true, (3151/20000)⟩, ⟨789, true, (115699/1000000)⟩, ⟨589, true, (4133/31250)⟩, ⟨36, true, (24363/250000)⟩, ⟨169, true, (12499/40000)⟩, ⟨148, true, (324903/1000000)⟩, ⟨347, true, (324147/1000000)⟩, ⟨45, true, (156179/500000)⟩, ⟨67, true, (2027/15625)⟩, ⟨37, true, (43583/200000)⟩, ⟨137, true, (25457/200000)⟩, ⟨478, true, (138903/1000000)⟩, ⟨567, true, (27331/250000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (362653/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134445769/251000000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 16, 18, 20, 24, 25, 26, 28, 30, 49, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [36, 47, 56, 10, 14, 52, 44], ⟨456, true, (67173/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [37, 48, 57, 11, 61, 14, 19], ⟨467, true, (17401/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [38, 49, 58, 12, 60, 19, 41], ⟨167, true, (98673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [38, 49, 9, 19, 7, 5, 12], ⟨578, true, (158533/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [29, 23, 19, 63, 61, 44, 15], ⟨179, true, (15113/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [29, 43, 11, 20, 19, 4, 48], ⟨457, true, (126457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 56, 60, 61, 59, 7, 0], ⟨567, true, (21911/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [30, 5, 55, 57, 29, 68, 65], ⟨16, true, (134581/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (134581/1000000)⟩, ⟨567, true, (21911/200000)⟩, ⟨457, true, (126457/1000000)⟩, ⟨179, true, (15113/125000)⟩, ⟨578, true, (158533/1000000)⟩, ⟨167, true, (98673/1000000)⟩, ⟨467, true, (17401/125000)⟩, ⟨456, true, (67173/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 49, 25, 9, 57, 52, 20], ⟨478, true, (69919/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [9, 30, 56, 57, 25, 14], ⟨36, true, (3901/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 49, 6, 51, 72, 32, 15], ⟨37, true, (218117/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [38, 19, 6, 50, 3, 67, 14], ⟨67, true, (130061/1000000)⟩⟩, ⟨.polynomial 56, [2, 19, 62], ⟨34, true, (13923/40000)⟩⟩, ⟨.polynomial 29, [50, 2, 72], ⟨357, false, (282689/500000)⟩⟩, ⟨.polynomial 57, [4, 70, 61], ⟨38, true, (11341/40000)⟩⟩, ⟨.polynomial 32, [65, 63, 13], ⟨347, true, (40651/125000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (40651/125000)⟩, ⟨38, true, (11341/40000)⟩, ⟨357, false, (282689/500000)⟩, ⟨34, true, (13923/40000)⟩, ⟨67, true, (130061/1000000)⟩, ⟨37, true, (218117/1000000)⟩, ⟨36, true, (3901/40000)⟩, ⟨478, true, (69919/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [33, 62, 11], ⟨139, true, (341189/1000000)⟩⟩, ⟨.polynomial 38, [59, 8, 56], ⟨148, true, (162919/500000)⟩⟩, ⟨.polynomial 39, [59, 14, 57], ⟨158, true, (344533/1000000)⟩⟩, ⟨.polynomial 40, [16, 14, 57], ⟨169, true, (312577/1000000)⟩⟩, ⟨.polynomial 53, [9, 67, 5, 68, 20], ⟨36, true, (48789/500000)⟩⟩, ⟨.polynomial 45, [65, 61, 64, 2, 47], ⟨589, true, (5319/40000)⟩⟩, ⟨.polynomial 5, [73, 62, 5, 67, 53], ⟨149, true, (121713/1000000)⟩⟩, ⟨.polynomial 54, [74, 79, 5, 2, 72, 15, 52], ⟨46, true, (157757/1000000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (157757/1000000)⟩, ⟨149, true, (121713/1000000)⟩, ⟨589, true, (5319/40000)⟩, ⟨36, true, (48789/500000)⟩, ⟨169, true, (312577/1000000)⟩, ⟨158, true, (344533/1000000)⟩, ⟨148, true, (162919/500000)⟩, ⟨139, true, (341189/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨46, true, (157757/1000000)⟩, ⟨149, true, (121713/1000000)⟩, ⟨589, true, (5319/40000)⟩, ⟨36, true, (48789/500000)⟩, ⟨169, true, (312577/1000000)⟩, ⟨148, true, (162919/500000)⟩, ⟨347, true, (40651/125000)⟩, ⟨357, false, (282689/500000)⟩, ⟨34, true, (13923/40000)⟩, ⟨67, true, (130061/1000000)⟩, ⟨37, true, (218117/1000000)⟩, ⟨478, true, (69919/500000)⟩, ⟨567, true, (21911/200000)⟩, ⟨578, true, (158533/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨56, false, (11429/15625)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134445769/251000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 15, 17, 20, 41, 44, 45, 46, 49, 50, 52, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 83, 84, 85, 86] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [29, 45, 1, 44, 32, 43, 19], ⟨79, true, (1169/12500)⟩⟩, ⟨.polynomial 14, [9, 29, 47, 16, 18, 12, 24], ⟨78, true, (38237/250000)⟩⟩, ⟨.polynomial 55, [5, 43, 38], ⟨38, true, (141789/500000)⟩⟩, ⟨.polynomial 17, [47, 1, 16], ⟨58, true, (404481/1000000)⟩⟩, ⟨.polynomial 52, [19, 11], ⟨358, true, (63309/500000)⟩⟩, ⟨.polynomial 25, [11, 29], ⟨357, true, (17761/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [33, 0, 50, 16, 32, 27], ⟨378, false, (478081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [33, 43, 48, 10, 52, 13, 18], ⟨467, true, (34889/250000)⟩⟩]
def state24 : List Endpoint := [⟨467, true, (34889/250000)⟩, ⟨378, false, (478081/1000000)⟩, ⟨357, true, (17761/100000)⟩, ⟨358, true, (63309/500000)⟩, ⟨58, true, (404481/1000000)⟩, ⟨38, true, (141789/500000)⟩, ⟨78, true, (38237/250000)⟩, ⟨79, true, (1169/12500)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [33, 43, 7, 18, 4, 3, 10], ⟨578, true, (159057/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 21, 18, 53, 51, 38, 13], ⟨179, true, (120917/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [32, 40, 24, 4, 48, 43, 15], ⟨478, true, (140181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [4, 27, 47, 48, 21, 8], ⟨36, true, (97593/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 40, 3, 42, 59, 29, 9], ⟨37, true, (218131/1000000)⟩⟩, ⟨.polynomial 56, [1, 13, 52], ⟨34, true, (6967/20000)⟩⟩, ⟨.polynomial 29, [41, 1, 58], ⟨357, false, (141341/250000)⟩⟩, ⟨.polynomial 57, [3, 56, 51], ⟨38, true, (283593/1000000)⟩⟩]
def state25 : List Endpoint := [⟨38, true, (283593/1000000)⟩, ⟨357, false, (141341/250000)⟩, ⟨34, true, (6967/20000)⟩, ⟨37, true, (218131/1000000)⟩, ⟨36, true, (97593/1000000)⟩, ⟨478, true, (140181/1000000)⟩, ⟨179, true, (120917/1000000)⟩, ⟨578, true, (159057/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [55, 53, 8], ⟨347, true, (81389/250000)⟩⟩, ⟨.polynomial 35, [31, 52, 7], ⟨139, true, (170601/500000)⟩⟩, ⟨.polynomial 38, [49, 7, 46], ⟨148, true, (326181/1000000)⟩⟩, ⟨.polynomial 39, [49, 10, 47], ⟨158, true, (345057/1000000)⟩⟩, ⟨.polynomial 53, [7, 56, 4, 57, 13], ⟨36, true, (97599/1000000)⟩⟩, ⟨.polynomial 45, [54, 50, 53, 1, 40], ⟨589, true, (66567/500000)⟩⟩, ⟨.polynomial 5, [62, 51, 4, 56, 44], ⟨149, true, (24343/200000)⟩⟩, ⟨.polynomial 48, [52, 68, 0, 67, 55, 66, 42], ⟨79, true, (93521/1000000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (93521/1000000)⟩, ⟨149, true, (24343/200000)⟩, ⟨589, true, (66567/500000)⟩, ⟨36, true, (97599/1000000)⟩, ⟨158, true, (345057/1000000)⟩, ⟨148, true, (326181/1000000)⟩, ⟨139, true, (170601/500000)⟩, ⟨347, true, (81389/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨79, true, (93521/1000000)⟩, ⟨589, true, (66567/500000)⟩, ⟨36, true, (97599/1000000)⟩, ⟨148, true, (326181/1000000)⟩, ⟨347, true, (81389/250000)⟩, ⟨357, false, (141341/250000)⟩, ⟨34, true, (6967/20000)⟩, ⟨37, true, (218131/1000000)⟩, ⟨478, true, (140181/1000000)⟩, ⟨578, true, (159057/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (52012103601/63001000000)⟩, ⟨358, false, (116554231/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (134445769/251000000)⟩]
theorem retainChecked27 : references state26 [0, 2, 3, 5, 7, 9, 10, 11, 13, 15, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 62, 63, 65, 68, 69, 70, 71] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 14, [6, 23, 35, 11, 13, 8, 18], ⟨78, true, (153041/1000000)⟩⟩, ⟨.polynomial 55, [3, 33, 29], ⟨38, true, (283599/1000000)⟩⟩, ⟨.polynomial 17, [35, 1, 11], ⟨58, true, (202549/500000)⟩⟩, ⟨.polynomial 52, [14, 8], ⟨358, true, (63311/500000)⟩⟩, ⟨.polynomial 25, [8, 23], ⟨357, true, (889/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [27, 0, 38, 12, 26, 21], ⟨378, false, (1494/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [27, 34, 38, 8, 40, 10, 14], ⟨467, true, (5587/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [27, 34, 7, 14, 4, 3, 8], ⟨578, true, (15917/100000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (15917/100000)⟩, ⟨467, true, (5587/40000)⟩, ⟨378, false, (1494/3125)⟩, ⟨357, true, (889/5000)⟩, ⟨358, true, (63311/500000)⟩, ⟨58, true, (202549/500000)⟩, ⟨38, true, (283599/1000000)⟩, ⟨78, true, (153041/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [25, 32, 18, 3, 38, 34, 11], ⟨478, true, (140301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [3, 21, 37, 38, 16, 7], ⟨36, true, (61/625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [25, 33, 2, 34, 46, 23, 8], ⟨37, true, (218133/1000000)⟩⟩, ⟨.polynomial 57, [1, 43, 39], ⟨38, true, (709/2500)⟩⟩, ⟨.polynomial 32, [43, 41, 5], ⟨347, true, (13027/40000)⟩⟩, ⟨.polynomial 38, [38, 4, 36], ⟨148, true, (326301/1000000)⟩⟩, ⟨.polynomial 53, [3, 42, 2, 43, 8], ⟨36, true, (97601/1000000)⟩⟩, ⟨.polynomial 25, [2, 34], ⟨357, true, (35573/200000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (35573/200000)⟩, ⟨36, true, (97601/1000000)⟩, ⟨148, true, (326301/1000000)⟩, ⟨347, true, (13027/40000)⟩, ⟨38, true, (709/2500)⟩, ⟨37, true, (218133/1000000)⟩, ⟨36, true, (61/625)⟩, ⟨478, true, (140301/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨357, true, (35573/200000)⟩, ⟨36, true, (97601/1000000)⟩, ⟨148, true, (326301/1000000)⟩, ⟨347, true, (13027/40000)⟩, ⟨478, true, (140301/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (232147173459/500000000000)⟩, ⟨38, false, (1545540248003/2750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 7, 26, 30, 33, 35, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 50] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [9, 14, 18, 1, 19, 3, 4], ⟨467, true, (34929/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [8, 12, 6, 1, 17, 14, 3], ⟨478, true, (140343/1000000)⟩⟩, ⟨.polynomial 32, [19, 17, 1], ⟨347, true, (81429/250000)⟩⟩, ⟨.polynomial 38, [15, 1, 13], ⟨148, true, (326343/1000000)⟩⟩, ⟨.polynomial 25, [1, 12], ⟨357, true, (177887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [14, 19, 23, 6, 24, 2, 3], ⟨467, true, (13973/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 17, 11, 1, 22, 19, 2], ⟨478, true, (140357/1000000)⟩⟩, ⟨.polynomial 32, [24, 22, 1], ⟨347, true, (32573/100000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (32573/100000)⟩, ⟨478, true, (140357/1000000)⟩, ⟨467, true, (13973/100000)⟩, ⟨357, true, (177887/1000000)⟩, ⟨148, true, (326343/1000000)⟩, ⟨347, true, (81429/250000)⟩, ⟨478, true, (140343/1000000)⟩, ⟨467, true, (34929/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [20, 1, 18], ⟨148, true, (326357/1000000)⟩⟩, ⟨.polynomial 25, [1, 17], ⟨357, true, (35579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [19, 24, 28, 11, 29, 2, 3], ⟨467, true, (27947/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 22, 16, 1, 27, 24, 2], ⟨478, true, (70181/500000)⟩⟩, ⟨.polynomial 32, [29, 27, 1], ⟨347, true, (65147/200000)⟩⟩, ⟨.polynomial 38, [25, 1, 23], ⟨148, true, (163181/500000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (163181/500000)⟩, ⟨347, true, (65147/200000)⟩, ⟨478, true, (70181/500000)⟩, ⟨467, true, (27947/200000)⟩, ⟨357, true, (35579/200000)⟩, ⟨148, true, (326357/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-163181/500000),[])]
def factor1 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-65147/200000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]
def factor7 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation8
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation8
def factor8 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation9
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation9
def factor9 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨148, true, (163181/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((163181/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (65147/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((65147/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation8.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation8.rel.index facts true).getD [] = (CoordinateRelation8.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation8.rel.terms) hs (by decide +kernel) hr
    unfold factor8
    norm_num [CoordinateRelation8.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation9.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation9.rel.index facts true).getD [] = (CoordinateRelation9.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation9.rel.terms) hs (by decide +kernel) hr
    unfold factor9
    norm_num [CoordinateRelation9.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((535943/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((26197/62500),(420089/500000)), ((31/251),(495221/1000000)), ((31/251),(307631/500000)), ((389273/1000000),(156699/200000)), ((89269/125000),1), ((31/251),(550133/1000000)), ((31/251),(31657/55000)), ((89269/125000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((535779/1000000),(220/251)), ((535879/1000000),(220/251)), ((535879/1000000),(220/251)), ((535879/1000000),(220/251)), ((418909/1000000),(33609/40000)), ((31/251),(9907/20000)), ((31/251),(307631/500000)), ((97243/250000),(156699/200000)), ((713909/1000000),1), ((31/251),(550133/1000000)), ((31/251),(31657/55000)), ((713909/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(550133/1000000)⟩, ⟨1,3,true,(535879/1000000)⟩, ⟨2,6,false,(33609/40000)⟩, ⟨3,8,false,(307631/500000)⟩, ⟨4,7,false,(9907/20000)⟩, ⟨5,5,true,(535879/1000000)⟩, ⟨6,2,true,(535779/1000000)⟩, ⟨7,4,true,(535879/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((535779/1000000),(220/251)), ((535943/1000000),(220/251)), ((535879/1000000),(220/251)), ((535943/1000000),(220/251)), ((104757/250000),(840189/1000000)), ((31/251),(495267/1000000)), ((31/251),(307631/500000)), ((7783/20000),(156699/200000)), ((178507/250000),1), ((31/251),(550133/1000000)), ((31/251),(31657/55000)), ((178507/250000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(104757/250000)⟩, ⟨9,9,true,(7783/20000)⟩, ⟨10,10,true,(178507/250000)⟩, ⟨10,13,true,(178507/250000)⟩, ⟨1,3,true,(535943/1000000)⟩, ⟨2,6,false,(840189/1000000)⟩, ⟨4,7,false,(495267/1000000)⟩, ⟨5,5,true,(535943/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((535879/1000000),(220/251)), ((535983/1000000),(220/251)), ((535943/1000000),(220/251)), ((535943/1000000),(220/251)), ((13097/31250),(420089/500000)), ((31/251),(495267/1000000)), ((31/251),(307631/500000)), ((15569/40000),(156699/200000)), ((89263/125000),1), ((31/251),(550133/1000000)), ((31/251),(31657/55000)), ((89263/125000),1)]
def cutGroup2 : List Cut := [⟨6,2,true,(535879/1000000)⟩, ⟨7,4,true,(535943/1000000)⟩, ⟨8,6,true,(13097/31250)⟩, ⟨9,9,true,(15569/40000)⟩, ⟨10,10,true,(89263/125000)⟩, ⟨10,13,true,(89263/125000)⟩, ⟨1,3,true,(535983/1000000)⟩, ⟨2,6,false,(420089/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨4,7,false,(495221/1000000)⟩, ⟨5,5,true,(535983/1000000)⟩, ⟨6,2,true,(535943/1000000)⟩, ⟨7,4,true,(535983/1000000)⟩, ⟨8,6,true,(26197/62500)⟩, ⟨9,9,true,(389273/1000000)⟩, ⟨10,10,true,(89269/125000)⟩, ⟨10,13,true,(89269/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact coordinate_bounds p hbox hs hstate30


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppmp
