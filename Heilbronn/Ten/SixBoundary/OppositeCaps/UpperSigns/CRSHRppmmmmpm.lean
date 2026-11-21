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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmm

/-! The scalar contradiction of the CR/SH route Rppmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmmpm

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

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (4,2,7) false, Bracket.fact (8,0,7) false, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7701109361599/172562500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,6,9) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((6074509/69025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((661837/15687500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  let tb11 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht3 (by rfl)
  let tb13 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,0) true) :: tb11
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (3,9,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb15 := (Bracket.fact (3,9,6) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb16 := (Bracket.fact (8,1,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (0,3,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
          [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((388538035649/687500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (8,0,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,2,7) false) := by
    apply Bracket.fact_intro (4,2,7) false
    change sarea (W 4) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 4 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (4,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (4,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,3,4)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
          [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (4,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (3,5,7) true) :: (Bracket.fact (2,7,8) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyTrace_sound (steps := [(⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false), (⟨3,0,5,7,9⟩, Bracket.fact (3,5,7) true)]) ht18 (by decide +kernel)
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (11991/25000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11991/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (5759397/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5759397/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1510758081/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1510758081/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (388538035649/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((388538035649/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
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
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (13009/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13009/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,7,8⟩
def clause : Clause := [[(-1,[34, 78]), (1,[37, 48]), (-1,[38, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(1,[34, 147]), (-1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [[(1,[135, 49]), (-1,[159, 34]), (-1,[139, 45]), (-1,[359, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(1,[137, 48]), (-1,[178, 34]), (-1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (1,[789, 34]), (-1,[389, 47]), (-1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (-1,[178, 34]), (1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (1,[478, 36]), (-1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 8 0 3 4 7
def clause : Clause := [[(-1,[34, 178]), (-1,[347, 18]), (-1,[47, 138]), (1,[37, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (8,7,1,0,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(1,[134, 79]), (-1,[149, 37]), (-1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(1,[37, 478]), (-1,[47, 378]), (-1,[78, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(-1,[68, 349]), (1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 58, 54], ⟨347, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [11, 49, 32], ⟨36, false, (379147/1000000)⟩⟩, ⟨.polynomial 2, [63, 57, 62, 61, 15], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [62, 55, 0, 59, 14], ⟨14, true, (2327/25000)⟩⟩, ⟨.polynomial 4, [63, 51, 61, 58, 13], ⟨37, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [64, 37, 0, 44, 4], ⟨36, true, (23179/200000)⟩⟩, ⟨.polynomial 6, [2, 44, 60, 46, 18], ⟨147, true, (107837/1000000)⟩⟩, ⟨.polynomial 7, [48, 27, 42, 30, 9], ⟨359, true, (24821/200000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (24821/200000)⟩, ⟨147, true, (107837/1000000)⟩, ⟨36, true, (23179/200000)⟩, ⟨37, true, (120173/1000000)⟩, ⟨14, true, (2327/25000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨36, false, (379147/1000000)⟩, ⟨347, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [5, 30, 57, 48, 11], ⟨14, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [49, 29, 42, 35, 13], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [30, 69, 43, 66, 2, 1, 14], ⟨49, true, (8753/62500)⟩⟩, ⟨.polynomial 11, [28, 70, 40, 2, 45, 65, 20], ⟨137, true, (2502/15625)⟩⟩, ⟨.polynomial 12, [41, 1, 39, 66, 40, 65, 24], ⟨789, true, (108381/1000000)⟩⟩, ⟨.polynomial 13, [52, 60, 45, 66, 51, 61, 23], ⟨467, true, (13391/125000)⟩⟩, ⟨.polynomial 14, [53, 59, 44, 67, 50, 62, 24], ⟨469, true, (17217/125000)⟩⟩, ⟨.polynomial 15, [66, 52, 32, 74, 65, 53, 21], ⟨78, true, (113107/1000000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (113107/1000000)⟩, ⟨469, true, (17217/125000)⟩, ⟨467, true, (13391/125000)⟩, ⟨789, true, (108381/1000000)⟩, ⟨137, true, (2502/15625)⟩, ⟨49, true, (8753/62500)⟩, ⟨149, true, (2259/20000)⟩, ⟨14, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 4, 41, 13, 70, 51, 22], ⟨57, true, (95417/1000000)⟩⟩, ⟨.polynomial 17, [71, 48, 1, 56, 70, 49, 15], ⟨478, true, (11899/100000)⟩⟩, ⟨.polynomial 18, [77, 35, 56, 68, 72, 52, 19], ⟨37, true, (154631/1000000)⟩⟩, ⟨.polynomial 19, [78, 37, 10, 51, 16, 5, 25], ⟨67, true, (49021/500000)⟩⟩, ⟨.polynomial 20, [60, 68, 11, 51, 17, 41, 32], ⟨168, true, (50299/500000)⟩⟩, ⟨.polynomial 21, [80, 38, 12, 50, 18, 3, 27], ⟨78, true, (61181/500000)⟩⟩, ⟨.polynomial 22, [81, 41, 63, 68, 78, 50, 33], ⟨479, true, (25947/250000)⟩⟩, ⟨.polynomial 23, [17, 71, 54], ⟨38, true, (60379/200000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (60379/200000)⟩, ⟨479, true, (25947/250000)⟩, ⟨78, true, (61181/500000)⟩, ⟨168, true, (50299/500000)⟩, ⟨67, true, (49021/500000)⟩, ⟨37, true, (154631/1000000)⟩, ⟨478, true, (11899/100000)⟩, ⟨57, true, (95417/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 2, 6], ⟨48, true, (20897/62500)⟩⟩, ⟨.polynomial 25, [5, 71, 39], ⟨69, true, (142021/500000)⟩⟩, ⟨.polynomial 26, [4, 72, 13], ⟨89, true, (323743/1000000)⟩⟩, ⟨.polynomial 27, [66, 59, 13], ⟨347, true, (36641/125000)⟩⟩, ⟨.polynomial 28, [67, 58, 13], ⟨349, true, (40467/125000)⟩⟩, ⟨.polynomial 29, [17, 57, 45], ⟨139, true, (21633/62500)⟩⟩, ⟨.polynomial 30, [23, 12, 47], ⟨148, true, (319827/1000000)⟩⟩, ⟨.polynomial 31, [60, 41], ⟨78, true, (124869/1000000)⟩⟩]
def state3 : List Endpoint := [⟨78, true, (124869/1000000)⟩, ⟨148, true, (319827/1000000)⟩, ⟨139, true, (21633/62500)⟩, ⟨349, true, (40467/125000)⟩, ⟨347, true, (36641/125000)⟩, ⟨89, true, (323743/1000000)⟩, ⟨69, true, (142021/500000)⟩, ⟨48, true, (20897/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 39], ⟨357, true, (154603/1000000)⟩⟩, ⟨.polynomial 33, [2, 33], ⟨489, true, (104107/1000000)⟩⟩, ⟨.polynomial 34, [78], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 35, [75], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [48, 8, 90, 17, 27, 76], ⟨147, true, (114557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [49, 9, 91, 18, 86, 7, 27], ⟨179, true, (62361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 5, 21, 19, 13, 75, 62], ⟨478, true, (135571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 70, 87, 33, 90, 27, 56], ⟨167, true, (52023/500000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (52023/500000)⟩, ⟨478, true, (135571/1000000)⟩, ⟨179, true, (62361/500000)⟩, ⟨147, true, (114557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (104107/1000000)⟩, ⟨357, true, (154603/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (52023/500000)⟩, ⟨478, true, (135571/1000000)⟩, ⟨179, true, (62361/500000)⟩, ⟨147, true, (114557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (104107/1000000)⟩, ⟨78, true, (124869/1000000)⟩, ⟨349, true, (40467/125000)⟩, ⟨347, true, (36641/125000)⟩, ⟨89, true, (323743/1000000)⟩, ⟨69, true, (142021/500000)⟩, ⟨38, true, (60379/200000)⟩, ⟨479, true, (25947/250000)⟩, ⟨168, true, (50299/500000)⟩, ⟨467, true, (13391/125000)⟩, ⟨789, true, (108381/1000000)⟩, ⟨137, true, (2502/15625)⟩, ⟨149, true, (2259/20000)⟩, ⟨14, true, (21567/200000)⟩, ⟨36, true, (23179/200000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨36, false, (379147/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 19, 26, 27, 28, 30, 31, 34, 37, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 55, 57, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 75, 77, 79, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 94, 96, 99, 100, 101] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [31, 46, 57, 20, 10, 42], ⟨689, true, (49593/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [31, 2, 8, 62, 33, 50], ⟨347, false, (584993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,8, true⟩, [32, 3, 9, 63, 33, 29], ⟨378, false, (46251/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [1, 18, 50, 53, 24, 22, 62], ⟨16, true, (12219/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [2, 19, 51, 54, 55, 21], ⟨136, true, (67893/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [2, 40, 51, 52, 13, 18, 11], ⟨469, true, (74039/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [30, 42, 7, 9, 69, 27, 18], ⟨37, true, (104239/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [30, 23, 9, 43, 3, 64, 18], ⟨67, true, (23899/200000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (23899/200000)⟩, ⟨37, true, (104239/500000)⟩, ⟨469, true, (74039/500000)⟩, ⟨136, true, (67893/500000)⟩, ⟨16, true, (12219/125000)⟩, ⟨378, false, (46251/100000)⟩, ⟨347, false, (584993/1000000)⟩, ⟨689, true, (49593/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [40, 1, 69], ⟨347, false, (134463/250000)⟩⟩, ⟨.polynomial 36, [70, 16, 10], ⟨48, true, (2209/6250)⟩⟩, ⟨.polynomial 37, [17, 66, 26], ⟨89, true, (261/800)⟩⟩, ⟨.polynomial 38, [61, 56, 5], ⟨349, true, (167039/500000)⟩⟩, ⟨.polynomial 39, [7, 58, 26], ⟨138, true, (41173/125000)⟩⟩, ⟨.polynomial 40, [30, 56, 15], ⟨139, true, (7557/20000)⟩⟩, ⟨.polynomial 41, [60, 59, 13], ⟨389, true, (142593/500000)⟩⟩, ⟨.polynomial 42, [18, 16, 51], ⟨148, true, (42891/125000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (42891/125000)⟩, ⟨389, true, (142593/500000)⟩, ⟨139, true, (7557/20000)⟩, ⟨138, true, (41173/125000)⟩, ⟨349, true, (167039/500000)⟩, ⟨89, true, (261/800)⟩, ⟨48, true, (2209/6250)⟩, ⟨347, false, (134463/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 43, [16, 18, 50], ⟨169, true, (40221/125000)⟩⟩, ⟨.polynomial 44, [53, 19, 33], ⟨189, true, (326103/1000000)⟩⟩, ⟨.polynomial 2, [83, 37, 82, 81, 51], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 5, [82, 66, 12, 69, 10], ⟨36, true, (156047/1000000)⟩⟩, ⟨.polynomial 45, [60, 38, 59, 4, 24], ⟨489, true, (138611/1000000)⟩⟩, ⟨.polynomial 7, [73, 58, 69, 60, 25], ⟨359, true, (194529/1000000)⟩⟩, ⟨.polynomial 8, [3, 40, 80, 73, 47], ⟨14, true, (11123/100000)⟩⟩, ⟨.polynomial 9, [74, 60, 9, 64, 49], ⟨149, true, (126879/1000000)⟩⟩]
def state7 : List Endpoint := [⟨149, true, (126879/1000000)⟩, ⟨14, true, (11123/100000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨489, true, (138611/1000000)⟩, ⟨36, true, (156047/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨189, true, (326103/1000000)⟩, ⟨169, true, (40221/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [61, 87, 10, 86, 2, 1, 50], ⟨49, true, (83793/500000)⟩⟩, ⟨.polynomial 11, [61, 88, 69, 2, 12, 86, 55], ⟨137, true, (167609/1000000)⟩⟩, ⟨.polynomial 12, [70, 1, 11, 87, 69, 16, 58], ⟨789, true, (31617/250000)⟩⟩, ⟨.polynomial 46, [3, 20, 13, 88, 15, 86, 55], ⟨79, true, (105717/1000000)⟩⟩, ⟨.polynomial 13, [78, 35, 75, 18, 37, 85, 59], ⟨467, true, (126947/1000000)⟩⟩, ⟨.polynomial 14, [79, 18, 74, 19, 17, 86, 60], ⟨469, true, (20853/125000)⟩⟩, ⟨.polynomial 47, [44, 18, 12, 80, 13, 79, 58], ⟨689, true, (21417/200000)⟩⟩, ⟨.polynomial 17, [92, 77, 38, 81, 21, 78, 53], ⟨478, true, (70067/500000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (70067/500000)⟩, ⟨689, true, (21417/200000)⟩, ⟨469, true, (20853/125000)⟩, ⟨467, true, (126947/1000000)⟩, ⟨79, true, (105717/1000000)⟩, ⟨789, true, (31617/250000)⟩, ⟨137, true, (167609/1000000)⟩, ⟨49, true, (83793/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (70067/500000)⟩, ⟨689, true, (21417/200000)⟩, ⟨469, true, (20853/125000)⟩, ⟨467, true, (126947/1000000)⟩, ⟨79, true, (105717/1000000)⟩, ⟨789, true, (31617/250000)⟩, ⟨137, true, (167609/1000000)⟩, ⟨49, true, (83793/500000)⟩, ⟨149, true, (126879/1000000)⟩, ⟨14, true, (11123/100000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨489, true, (138611/1000000)⟩, ⟨36, true, (156047/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨169, true, (40221/125000)⟩, ⟨347, false, (134463/250000)⟩, ⟨67, true, (23899/200000)⟩, ⟨37, true, (104239/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 23, 24, 25, 36, 37, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [45, 49, 9, 41, 13, 34, 29], ⟨168, true, (25299/250000)⟩⟩, ⟨.polynomial 21, [56, 33, 10, 40, 14, 1, 26], ⟨78, true, (126321/1000000)⟩⟩, ⟨.polynomial 48, [31, 14, 46], ⟨46, false, (590283/1000000)⟩⟩, ⟨.polynomial 23, [15, 52, 44], ⟨38, true, (342047/1000000)⟩⟩, ⟨.polynomial 49, [57, 20, 7], ⟨46, true, (169721/500000)⟩⟩, ⟨.polynomial 24, [58, 3, 5], ⟨48, true, (71891/200000)⟩⟩, ⟨.polynomial 26, [4, 10, 11], ⟨89, true, (179253/500000)⟩⟩, ⟨.polynomial 27, [51, 49, 10], ⟨347, true, (312947/1000000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (312947/1000000)⟩, ⟨89, true, (179253/500000)⟩, ⟨48, true, (71891/200000)⟩, ⟨46, true, (169721/500000)⟩, ⟨38, true, (342047/1000000)⟩, ⟨46, false, (590283/1000000)⟩, ⟨78, true, (126321/1000000)⟩, ⟨168, true, (25299/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [52, 48, 10], ⟨349, true, (44103/125000)⟩⟩, ⟨.polynomial 50, [50, 49, 10], ⟨389, true, (58617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [39, 2, 63, 27, 39], ⟨37, false, (433383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [40, 3, 64, 28, 20, 56], ⟨147, true, (118369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [41, 4, 65, 29, 6, 55], ⟨478, true, (18041/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [41, 54, 62, 25, 20, 4, 24], ⟨469, true, (178629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [42, 55, 63, 26, 65, 20, 46], ⟨167, true, (105277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [43, 56, 64, 27, 8, 5], ⟨689, true, (4289/40000)⟩⟩]
def state10 : List Endpoint := [⟨689, true, (4289/40000)⟩, ⟨167, true, (105277/1000000)⟩, ⟨469, true, (178629/1000000)⟩, ⟨478, true, (18041/125000)⟩, ⟨147, true, (118369/1000000)⟩, ⟨37, false, (433383/1000000)⟩, ⟨389, true, (58617/200000)⟩, ⟨349, true, (44103/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [13, 19, 32, 69, 66, 24, 30], ⟨179, true, (135901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [32, 20, 59, 61, 30, 26, 68], ⟨16, true, (99709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [33, 21, 60, 62, 63, 24], ⟨136, true, (7449/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [40, 51, 6, 7, 74, 32, 15], ⟨37, true, (10861/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [41, 52, 7, 8, 15, 2, 69], ⟨67, true, (124723/1000000)⟩⟩, ⟨.polynomial 0, [50, 1, 74], ⟨347, false, (52911/100000)⟩⟩, ⟨.polynomial 36, [75, 20, 9], ⟨48, true, (363649/1000000)⟩⟩, ⟨.polynomial 51, [2, 27, 53], ⟨69, true, (4043/12500)⟩⟩]
def state11 : List Endpoint := [⟨69, true, (4043/12500)⟩, ⟨48, true, (363649/1000000)⟩, ⟨347, false, (52911/100000)⟩, ⟨67, true, (124723/1000000)⟩, ⟨37, true, (10861/50000)⟩, ⟨136, true, (7449/50000)⟩, ⟨16, true, (99709/1000000)⟩, ⟨179, true, (135901/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [68, 64, 10], ⟨349, true, (364629/1000000)⟩⟩, ⟨.polynomial 39, [6, 66, 24], ⟨138, true, (42897/125000)⟩⟩, ⟨.polynomial 40, [32, 64, 9], ⟨139, true, (39651/100000)⟩⟩, ⟨.polynomial 41, [68, 67, 11], ⟨389, true, (11729/40000)⟩⟩, ⟨.polynomial 42, [16, 15, 60], ⟨148, true, (355697/1000000)⟩⟩, ⟨.polynomial 43, [14, 12, 59], ⟨169, true, (167089/500000)⟩⟩, ⟨.polynomial 5, [85, 72, 10, 74, 8], ⟨36, true, (80081/500000)⟩⟩, ⟨.polynomial 45, [67, 39, 66, 2, 49], ⟨489, true, (29333/200000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (29333/200000)⟩, ⟨36, true, (80081/500000)⟩, ⟨169, true, (167089/500000)⟩, ⟨148, true, (355697/1000000)⟩, ⟨389, true, (11729/40000)⟩, ⟨139, true, (39651/100000)⟩, ⟨138, true, (42897/125000)⟩, ⟨349, true, (364629/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨489, true, (29333/200000)⟩, ⟨36, true, (80081/500000)⟩, ⟨169, true, (167089/500000)⟩, ⟨389, true, (11729/40000)⟩, ⟨139, true, (39651/100000)⟩, ⟨138, true, (42897/125000)⟩, ⟨349, true, (364629/1000000)⟩, ⟨69, true, (4043/12500)⟩, ⟨48, true, (363649/1000000)⟩, ⟨347, false, (52911/100000)⟩, ⟨67, true, (124723/1000000)⟩, ⟨37, true, (10861/50000)⟩, ⟨37, false, (433383/1000000)⟩, ⟨347, true, (312947/1000000)⟩, ⟨89, true, (179253/500000)⟩, ⟨78, true, (126321/1000000)⟩, ⟨149, true, (126879/1000000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21, 24, 25, 30, 40, 42, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 52, [56, 4, 50, 19, 26], ⟨13, true, (21829/200000)⟩⟩, ⟨.polynomial 8, [0, 17, 51, 46, 23], ⟨14, true, (14201/125000)⟩⟩, ⟨.polynomial 9, [47, 35, 6, 39, 25], ⟨149, true, (32377/250000)⟩⟩, ⟨.polynomial 53, [56, 42, 18, 16, 15], ⟨478, true, (151087/1000000)⟩⟩, ⟨.polynomial 10, [37, 59, 8, 58, 21, 2, 27], ⟨49, true, (34307/200000)⟩⟩, ⟨.polynomial 11, [37, 60, 44, 3, 10, 58, 32], ⟨137, true, (170193/1000000)⟩⟩, ⟨.polynomial 12, [45, 1, 9, 59, 44, 14, 35], ⟨789, true, (129803/1000000)⟩⟩, ⟨.polynomial 46, [4, 18, 11, 60, 13, 58, 32], ⟨79, true, (14107/125000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (14107/125000)⟩, ⟨789, true, (129803/1000000)⟩, ⟨137, true, (170193/1000000)⟩, ⟨49, true, (34307/200000)⟩, ⟨478, true, (151087/1000000)⟩, ⟨149, true, (32377/250000)⟩, ⟨14, true, (14201/125000)⟩, ⟨13, true, (21829/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [52, 23, 50, 16, 21, 57, 36], ⟨467, true, (132127/1000000)⟩⟩, ⟨.polynomial 14, [53, 23, 49, 17, 15, 58, 37], ⟨469, true, (4471/25000)⟩⟩, ⟨.polynomial 54, [59, 16, 24, 54, 17, 53, 39], ⟨689, true, (115963/1000000)⟩⟩, ⟨.polynomial 20, [56, 60, 9, 52, 10, 45, 40], ⟨168, true, (50789/500000)⟩⟩, ⟨.polynomial 21, [67, 44, 10, 51, 11, 8, 37], ⟨78, true, (128613/1000000)⟩⟩, ⟨.polynomial 48, [42, 14, 57], ⟨46, false, (73271/125000)⟩⟩, ⟨.polynomial 23, [15, 63, 55], ⟨38, true, (173081/500000)⟩⟩, ⟨.polynomial 24, [68, 2, 11], ⟨48, true, (3727/10000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (3727/10000)⟩, ⟨38, true, (173081/500000)⟩, ⟨46, false, (73271/125000)⟩, ⟨78, true, (128613/1000000)⟩, ⟨168, true, (50789/500000)⟩, ⟨689, true, (115963/1000000)⟩, ⟨469, true, (4471/25000)⟩, ⟨467, true, (132127/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [26, 8, 46], ⟨69, true, (330579/1000000)⟩⟩, ⟨.polynomial 26, [4, 9, 10], ⟨89, true, (46409/125000)⟩⟩, ⟨.polynomial 27, [62, 60, 9], ⟨347, true, (318127/1000000)⟩⟩, ⟨.polynomial 28, [63, 59, 9], ⟨349, true, (9121/25000)⟩⟩, ⟨.polynomial 50, [61, 60, 9], ⟨389, true, (301963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [50, 2, 74, 32, 50], ⟨37, false, (428203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [51, 3, 75, 33, 20, 67], ⟨147, true, (119957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [52, 4, 76, 34, 7, 66], ⟨478, true, (151567/1000000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (151567/1000000)⟩, ⟨147, true, (119957/1000000)⟩, ⟨37, false, (428203/1000000)⟩, ⟨389, true, (301963/1000000)⟩, ⟨349, true, (9121/25000)⟩, ⟨347, true, (318127/1000000)⟩, ⟨89, true, (46409/125000)⟩, ⟨69, true, (330579/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [52, 65, 73, 25, 19, 4, 24], ⟨469, true, (9333/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 66, 74, 26, 76, 19, 57], ⟨167, true, (52851/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [12, 17, 36, 79, 76, 23, 28], ⟨179, true, (17379/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [36, 18, 69, 71, 26, 25, 78], ⟨16, true, (100653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [37, 19, 70, 72, 73, 22], ⟨136, true, (18987/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [50, 61, 5, 6, 84, 28, 14], ⟨37, true, (219137/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [50, 23, 3, 62, 2, 79, 13], ⟨67, true, (126461/1000000)⟩⟩, ⟨.polynomial 0, [60, 1, 84], ⟨347, false, (527193/1000000)⟩⟩]
def state16 : List Endpoint := [⟨347, false, (527193/1000000)⟩, ⟨67, true, (126461/1000000)⟩, ⟨37, true, (219137/1000000)⟩, ⟨136, true, (18987/125000)⟩, ⟨16, true, (100653/1000000)⟩, ⟨179, true, (17379/125000)⟩, ⟨167, true, (52851/500000)⟩, ⟨469, true, (9333/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [2, 24, 70], ⟨39, true, (424993/1000000)⟩⟩, ⟨.polynomial 36, [86, 20, 9], ⟨48, true, (18659/50000)⟩⟩, ⟨.polynomial 51, [3, 26, 64], ⟨69, true, (332317/1000000)⟩⟩, ⟨.polynomial 38, [79, 75, 10], ⟨349, true, (18633/50000)⟩⟩, ⟨.polynomial 39, [7, 77, 24], ⟨138, true, (173237/500000)⟩⟩, ⟨.polynomial 40, [31, 75, 10], ⟨139, true, (16089/40000)⟩⟩, ⟨.polynomial 42, [15, 14, 70], ⟨148, true, (91131/250000)⟩⟩, ⟨.polynomial 43, [13, 12, 69], ⟨169, true, (168867/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (168867/500000)⟩, ⟨148, true, (91131/250000)⟩, ⟨139, true, (16089/40000)⟩, ⟨138, true, (173237/500000)⟩, ⟨349, true, (18633/50000)⟩, ⟨69, true, (332317/1000000)⟩, ⟨48, true, (18659/50000)⟩, ⟨39, true, (424993/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨169, true, (168867/500000)⟩, ⟨148, true, (91131/250000)⟩, ⟨139, true, (16089/40000)⟩, ⟨138, true, (173237/500000)⟩, ⟨349, true, (18633/50000)⟩, ⟨69, true, (332317/1000000)⟩, ⟨48, true, (18659/50000)⟩, ⟨39, true, (424993/1000000)⟩, ⟨347, false, (527193/1000000)⟩, ⟨67, true, (126461/1000000)⟩, ⟨37, true, (219137/1000000)⟩, ⟨37, false, (428203/1000000)⟩, ⟨389, true, (301963/1000000)⟩, ⟨347, true, (318127/1000000)⟩, ⟨89, true, (46409/125000)⟩, ⟨78, true, (128613/1000000)⟩, ⟨149, true, (32377/250000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 21, 22, 27, 37, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 5, [55, 42, 10, 44, 8], ⟨36, true, (80541/500000)⟩⟩, ⟨.polynomial 45, [37, 17, 36, 2, 19], ⟨489, true, (75073/500000)⟩⟩, ⟨.polynomial 52, [58, 4, 52, 21, 28], ⟨13, true, (110069/1000000)⟩⟩, ⟨.polynomial 8, [0, 19, 53, 48, 25], ⟨14, true, (57099/500000)⟩⟩, ⟨.polynomial 9, [49, 37, 6, 41, 27], ⟨149, true, (130313/1000000)⟩⟩, ⟨.polynomial 53, [58, 44, 20, 18, 16], ⟨478, true, (78073/500000)⟩⟩, ⟨.polynomial 10, [39, 61, 8, 60, 23, 2, 29], ⟨49, true, (172713/1000000)⟩⟩, ⟨.polynomial 11, [39, 62, 46, 3, 10, 60, 34], ⟨137, true, (170819/1000000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (170819/1000000)⟩, ⟨49, true, (172713/1000000)⟩, ⟨478, true, (78073/500000)⟩, ⟨149, true, (130313/1000000)⟩, ⟨14, true, (57099/500000)⟩, ⟨13, true, (110069/1000000)⟩, ⟨489, true, (75073/500000)⟩, ⟨36, true, (80541/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [47, 1, 20, 61, 46, 14, 37], ⟨789, true, (66109/500000)⟩⟩, ⟨.polynomial 46, [4, 19, 11, 62, 13, 60, 34], ⟨79, true, (114799/1000000)⟩⟩, ⟨.polynomial 13, [54, 25, 52, 16, 23, 59, 38], ⟨467, true, (5397/40000)⟩⟩, ⟨.polynomial 54, [60, 15, 25, 55, 16, 54, 40], ⟨689, true, (119251/1000000)⟩⟩, ⟨.polynomial 56, [67, 45, 16, 64, 19, 49, 35], ⟨49, true, (86531/500000)⟩⟩, ⟨.polynomial 20, [58, 62, 9, 54, 10, 47, 42], ⟨168, true, (50873/500000)⟩⟩, ⟨.polynomial 21, [69, 46, 10, 53, 11, 8, 39], ⟨78, true, (25919/200000)⟩⟩, ⟨.polynomial 48, [44, 14, 59], ⟨46, false, (18289/31250)⟩⟩]
def state19 : List Endpoint := [⟨46, false, (18289/31250)⟩, ⟨78, true, (25919/200000)⟩, ⟨168, true, (50873/500000)⟩, ⟨49, true, (86531/500000)⟩, ⟨689, true, (119251/1000000)⟩, ⟨467, true, (5397/40000)⟩, ⟨79, true, (114799/1000000)⟩, ⟨789, true, (66109/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [15, 65, 57], ⟨38, true, (173541/500000)⟩⟩, ⟨.polynomial 24, [70, 2, 11], ⟨48, true, (378741/1000000)⟩⟩, ⟨.polynomial 25, [27, 8, 48], ⟨69, true, (16713/50000)⟩⟩, ⟨.polynomial 26, [4, 9, 10], ⟨89, true, (94153/250000)⟩⟩, ⟨.polynomial 27, [64, 62, 9], ⟨347, true, (12837/40000)⟩⟩, ⟨.polynomial 50, [62, 61, 9], ⟨389, true, (305251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [51, 1, 75, 32, 51], ⟨37, false, (85081/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [52, 2, 76, 33, 19, 68], ⟨147, true, (120561/1000000)⟩⟩]
def state20 : List Endpoint := [⟨147, true, (120561/1000000)⟩, ⟨37, false, (85081/200000)⟩, ⟨389, true, (305251/1000000)⟩, ⟨347, true, (12837/40000)⟩, ⟨89, true, (94153/250000)⟩, ⟨69, true, (16713/50000)⟩, ⟨48, true, (378741/1000000)⟩, ⟨38, true, (173541/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [52, 65, 73, 23, 11, 28, 22], ⟨469, true, (190533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 66, 74, 24, 76, 17, 57], ⟨167, true, (21161/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [10, 15, 35, 79, 76, 21, 26], ⟨179, true, (8747/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [35, 16, 69, 71, 24, 23, 78], ⟨16, true, (101107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [36, 17, 70, 72, 73, 20], ⟨136, true, (152559/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [50, 61, 23, 5, 84, 26, 12], ⟨37, true, (220137/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [50, 21, 3, 62, 2, 79, 11], ⟨67, true, (127071/1000000)⟩⟩, ⟨.polynomial 0, [60, 1, 84], ⟨347, false, (526193/1000000)⟩⟩]
def state21 : List Endpoint := [⟨347, false, (526193/1000000)⟩, ⟨67, true, (127071/1000000)⟩, ⟨37, true, (220137/1000000)⟩, ⟨136, true, (152559/1000000)⟩, ⟨16, true, (101107/1000000)⟩, ⟨179, true, (8747/62500)⟩, ⟨167, true, (21161/200000)⟩, ⟨469, true, (190533/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [2, 22, 70], ⟨39, true, (13373/31250)⟩⟩, ⟨.polynomial 51, [2, 23, 63], ⟨69, true, (33487/100000)⟩⟩, ⟨.polynomial 38, [78, 74, 9], ⟨349, true, (376533/1000000)⟩⟩, ⟨.polynomial 39, [6, 76, 21], ⟨138, true, (69461/200000)⟩⟩, ⟨.polynomial 40, [28, 74, 9], ⟨139, true, (403771/1000000)⟩⟩, ⟨.polynomial 42, [13, 31, 69], ⟨148, true, (369707/1000000)⟩⟩, ⟨.polynomial 43, [12, 11, 68], ⟨169, true, (338757/1000000)⟩⟩, ⟨.polynomial 5, [94, 81, 9, 83, 7], ⟨36, true, (32313/200000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (32313/200000)⟩, ⟨169, true, (338757/1000000)⟩, ⟨148, true, (369707/1000000)⟩, ⟨139, true, (403771/1000000)⟩, ⟨138, true, (69461/200000)⟩, ⟨349, true, (376533/1000000)⟩, ⟨69, true, (33487/100000)⟩, ⟨39, true, (13373/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨36, true, (32313/200000)⟩, ⟨169, true, (338757/1000000)⟩, ⟨148, true, (369707/1000000)⟩, ⟨139, true, (403771/1000000)⟩, ⟨138, true, (69461/200000)⟩, ⟨349, true, (376533/1000000)⟩, ⟨69, true, (33487/100000)⟩, ⟨39, true, (13373/31250)⟩, ⟨347, false, (526193/1000000)⟩, ⟨67, true, (127071/1000000)⟩, ⟨37, true, (220137/1000000)⟩, ⟨37, false, (85081/200000)⟩, ⟨389, true, (305251/1000000)⟩, ⟨347, true, (12837/40000)⟩, ⟨89, true, (94153/250000)⟩, ⟨48, true, (378741/1000000)⟩, ⟨38, true, (173541/500000)⟩, ⟨78, true, (25919/200000)⟩, ⟨49, true, (86531/500000)⟩, ⟨149, true, (130313/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 22, 23, 25, 27, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [38, 19, 37, 2, 20], ⟨489, true, (75983/500000)⟩⟩, ⟨.polynomial 52, [58, 4, 53, 22, 29], ⟨13, true, (110319/1000000)⟩⟩, ⟨.polynomial 8, [0, 21, 54, 49, 26], ⟨14, true, (114373/1000000)⟩⟩, ⟨.polynomial 9, [50, 38, 6, 42, 28], ⟨149, true, (130531/1000000)⟩⟩, ⟨.polynomial 53, [59, 45, 21, 17, 15], ⟨478, true, (158759/1000000)⟩⟩, ⟨.polynomial 11, [39, 61, 46, 2, 9, 60, 34], ⟨137, true, (170987/1000000)⟩⟩, ⟨.polynomial 12, [47, 24, 18, 61, 46, 21, 37], ⟨789, true, (26663/200000)⟩⟩, ⟨.polynomial 46, [3, 17, 10, 62, 12, 60, 34], ⟨79, true, (115577/1000000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (115577/1000000)⟩, ⟨789, true, (26663/200000)⟩, ⟨137, true, (170987/1000000)⟩, ⟨478, true, (158759/1000000)⟩, ⟨149, true, (130531/1000000)⟩, ⟨14, true, (114373/1000000)⟩, ⟨13, true, (110319/1000000)⟩, ⟨489, true, (75983/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [54, 25, 52, 23, 21, 59, 38], ⟨467, true, (68231/500000)⟩⟩, ⟨.polynomial 57, [54, 66, 24, 30, 25, 57, 40], ⟨128, true, (175691/500000)⟩⟩, ⟨.polynomial 54, [61, 15, 24, 56, 16, 55, 41], ⟨689, true, (24111/200000)⟩⟩, ⟨.polynomial 56, [67, 46, 16, 65, 18, 50, 36], ⟨49, true, (2717/15625)⟩⟩, ⟨.polynomial 20, [59, 63, 9, 55, 10, 48, 43], ⟨168, true, (101793/1000000)⟩⟩, ⟨.polynomial 21, [69, 47, 10, 54, 11, 8, 40], ⟨78, true, (5201/40000)⟩⟩, ⟨.polynomial 48, [45, 14, 60], ⟨46, false, (116953/200000)⟩⟩, ⟨.polynomial 23, [15, 66, 58], ⟨38, true, (69513/200000)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (69513/200000)⟩, ⟨46, false, (116953/200000)⟩, ⟨78, true, (5201/40000)⟩, ⟨168, true, (101793/1000000)⟩, ⟨49, true, (2717/15625)⟩, ⟨689, true, (24111/200000)⟩, ⟨128, true, (175691/500000)⟩, ⟨467, true, (68231/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [71, 2, 11], ⟨48, true, (47723/125000)⟩⟩, ⟨.polynomial 25, [26, 9, 49], ⟨69, true, (10489/31250)⟩⟩, ⟨.polynomial 26, [4, 10, 11], ⟨89, true, (378917/1000000)⟩⟩, ⟨.polynomial 27, [65, 63, 10], ⟨347, true, (161231/500000)⟩⟩, ⟨.polynomial 50, [63, 62, 9], ⟨389, true, (61311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [52, 1, 76, 31, 52], ⟨37, false, (105967/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [53, 2, 77, 32, 19, 69], ⟨147, true, (60419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [53, 66, 74, 23, 11, 28, 22], ⟨469, true, (12033/62500)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (12033/62500)⟩, ⟨147, true, (60419/500000)⟩, ⟨37, false, (105967/250000)⟩, ⟨389, true, (61311/200000)⟩, ⟨347, true, (161231/500000)⟩, ⟨89, true, (378917/1000000)⟩, ⟨69, true, (10489/31250)⟩, ⟨48, true, (47723/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 67, 75, 24, 77, 18, 58], ⟨167, true, (105833/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [10, 16, 34, 80, 77, 21, 26], ⟨179, true, (1753/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 17, 70, 72, 24, 23, 79], ⟨16, true, (25317/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [35, 18, 71, 73, 74, 21], ⟨136, true, (76439/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [51, 62, 23, 5, 84, 26, 12], ⟨37, true, (689/3125)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [51, 22, 3, 63, 2, 80, 11], ⟨67, true, (63651/500000)⟩⟩, ⟨.polynomial 0, [61, 1, 85], ⟨347, false, (10517/20000)⟩⟩, ⟨.polynomial 55, [2, 23, 71], ⟨39, true, (429057/1000000)⟩⟩]
def state26 : List Endpoint := [⟨39, true, (429057/1000000)⟩, ⟨347, false, (10517/20000)⟩, ⟨67, true, (63651/500000)⟩, ⟨37, true, (689/3125)⟩, ⟨136, true, (76439/500000)⟩, ⟨16, true, (25317/250000)⟩, ⟨179, true, (1753/12500)⟩, ⟨167, true, (105833/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 51, [2, 24, 64], ⟨69, true, (335879/1000000)⟩⟩, ⟨.polynomial 38, [79, 75, 9], ⟨349, true, (11829/31250)⟩⟩, ⟨.polynomial 39, [6, 77, 21], ⟨138, true, (347671/1000000)⟩⟩, ⟨.polynomial 40, [29, 75, 9], ⟨139, true, (404227/1000000)⟩⟩, ⟨.polynomial 42, [13, 31, 70], ⟨148, true, (372597/1000000)⟩⟩, ⟨.polynomial 43, [12, 11, 69], ⟨169, true, (339073/1000000)⟩⟩, ⟨.polynomial 44, [72, 12, 31], ⟨189, true, (73311/200000)⟩⟩, ⟨.polynomial 5, [95, 83, 10, 85, 8], ⟨36, true, (161731/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (161731/1000000)⟩, ⟨189, true, (73311/200000)⟩, ⟨169, true, (339073/1000000)⟩, ⟨148, true, (372597/1000000)⟩, ⟨139, true, (404227/1000000)⟩, ⟨138, true, (347671/1000000)⟩, ⟨349, true, (11829/31250)⟩, ⟨69, true, (335879/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨36, true, (161731/1000000)⟩, ⟨189, true, (73311/200000)⟩, ⟨169, true, (339073/1000000)⟩, ⟨148, true, (372597/1000000)⟩, ⟨139, true, (404227/1000000)⟩, ⟨138, true, (347671/1000000)⟩, ⟨349, true, (11829/31250)⟩, ⟨69, true, (335879/1000000)⟩, ⟨39, true, (429057/1000000)⟩, ⟨347, false, (10517/20000)⟩, ⟨67, true, (63651/500000)⟩, ⟨37, true, (689/3125)⟩, ⟨37, false, (105967/250000)⟩, ⟨389, true, (61311/200000)⟩, ⟨347, true, (161231/500000)⟩, ⟨89, true, (378917/1000000)⟩, ⟨48, true, (47723/125000)⟩, ⟨38, true, (69513/200000)⟩, ⟨78, true, (5201/40000)⟩, ⟨49, true, (2717/15625)⟩, ⟨128, true, (175691/500000)⟩, ⟨149, true, (130531/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 23, 24, 26, 28, 30, 36, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [39, 21, 38, 3, 22], ⟨489, true, (152911/1000000)⟩⟩, ⟨.polynomial 52, [59, 5, 54, 24, 30], ⟨13, true, (13799/125000)⟩⟩, ⟨.polynomial 58, [60, 3, 55, 22, 31], ⟨18, true, (116001/1000000)⟩⟩, ⟨.polynomial 8, [1, 24, 56, 51, 28], ⟨14, true, (57211/500000)⟩⟩, ⟨.polynomial 9, [52, 40, 8, 44, 30], ⟨149, true, (26119/200000)⟩⟩, ⟨.polynomial 53, [61, 47, 23, 19, 17], ⟨478, true, (40033/250000)⟩⟩, ⟨.polynomial 11, [41, 63, 48, 2, 11, 62, 36], ⟨137, true, (3421/20000)⟩⟩, ⟨.polynomial 12, [49, 26, 20, 63, 48, 23, 39], ⟨789, true, (134071/1000000)⟩⟩]
def state28 : List Endpoint := [⟨789, true, (134071/1000000)⟩, ⟨137, true, (3421/20000)⟩, ⟨478, true, (40033/250000)⟩, ⟨149, true, (26119/200000)⟩, ⟨14, true, (57211/500000)⟩, ⟨18, true, (116001/1000000)⟩, ⟨13, true, (13799/125000)⟩, ⟨489, true, (152911/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [3, 19, 12, 64, 14, 62, 36], ⟨79, true, (1811/15625)⟩⟩, ⟨.polynomial 13, [56, 27, 54, 25, 23, 61, 40], ⟨467, true, (68643/500000)⟩⟩, ⟨.polynomial 57, [56, 68, 26, 33, 27, 59, 42], ⟨128, true, (88173/250000)⟩⟩, ⟨.polynomial 54, [63, 17, 26, 58, 18, 57, 43], ⟨689, true, (121143/1000000)⟩⟩, ⟨.polynomial 56, [69, 48, 18, 67, 20, 52, 38], ⟨49, true, (87129/500000)⟩⟩, ⟨.polynomial 20, [61, 65, 9, 57, 11, 50, 45], ⟨168, true, (101807/1000000)⟩⟩, ⟨.polynomial 21, [71, 49, 10, 56, 12, 8, 42], ⟨78, true, (65113/500000)⟩⟩, ⟨.polynomial 48, [47, 15, 62], ⟨46, false, (584599/1000000)⟩⟩]
def state29 : List Endpoint := [⟨46, false, (584599/1000000)⟩, ⟨78, true, (65113/500000)⟩, ⟨168, true, (101807/1000000)⟩, ⟨49, true, (87129/500000)⟩, ⟨689, true, (121143/1000000)⟩, ⟨128, true, (88173/250000)⟩, ⟨467, true, (68643/500000)⟩, ⟨79, true, (1811/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [16, 68, 60], ⟨38, true, (347731/1000000)⟩⟩, ⟨.polynomial 49, [73, 27, 7], ⟨46, true, (89397/250000)⟩⟩, ⟨.polynomial 24, [74, 3, 12], ⟨48, true, (191679/500000)⟩⟩, ⟨.polynomial 26, [4, 10, 11], ⟨89, true, (380201/1000000)⟩⟩, ⟨.polynomial 27, [67, 65, 10], ⟨347, true, (161643/500000)⟩⟩, ⟨.polynomial 50, [65, 64, 9], ⟨389, true, (307143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [54, 1, 78, 33, 54], ⟨37, false, (105761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,8, true⟩, [55, 2, 79, 34, 54, 50], ⟨378, false, (28157/62500)⟩⟩]
def state30 : List Endpoint := [⟨378, false, (28157/62500)⟩, ⟨37, false, (105761/250000)⟩, ⟨389, true, (307143/1000000)⟩, ⟨347, true, (161643/500000)⟩, ⟨89, true, (380201/1000000)⟩, ⟨48, true, (191679/500000)⟩, ⟨46, true, (89397/250000)⟩, ⟨38, true, (347731/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [56, 3, 80, 35, 20, 72], ⟨147, true, (120969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [56, 69, 77, 25, 12, 31, 24], ⟨469, true, (193551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 70, 78, 26, 80, 19, 61], ⟨167, true, (105843/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [11, 17, 37, 83, 80, 22, 29], ⟨179, true, (35083/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [37, 18, 73, 75, 76, 21], ⟨136, true, (152989/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [5, 63, 73, 74, 27, 83, 26], ⟨16, true, (50669/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [54, 65, 24, 5, 87, 28, 13], ⟨37, true, (220601/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [55, 66, 25, 6, 13, 1, 83], ⟨67, true, (127451/1000000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (127451/1000000)⟩, ⟨37, true, (220601/1000000)⟩, ⟨16, true, (50669/500000)⟩, ⟨136, true, (152989/1000000)⟩, ⟨179, true, (35083/250000)⟩, ⟨167, true, (105843/1000000)⟩, ⟨469, true, (193551/1000000)⟩, ⟨147, true, (120969/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨67, true, (127451/1000000)⟩, ⟨37, true, (220601/1000000)⟩, ⟨136, true, (152989/1000000)⟩, ⟨179, true, (35083/250000)⟩, ⟨167, true, (105843/1000000)⟩, ⟨469, true, (193551/1000000)⟩, ⟨147, true, (120969/1000000)⟩, ⟨37, false, (105761/250000)⟩, ⟨389, true, (307143/1000000)⟩, ⟨347, true, (161643/500000)⟩, ⟨89, true, (380201/1000000)⟩, ⟨48, true, (191679/500000)⟩, ⟨38, true, (347731/1000000)⟩, ⟨78, true, (65113/500000)⟩, ⟨168, true, (101807/1000000)⟩, ⟨49, true, (87129/500000)⟩, ⟨128, true, (88173/250000)⟩, ⟨79, true, (1811/15625)⟩, ⟨789, true, (134071/1000000)⟩, ⟨137, true, (3421/20000)⟩, ⟨478, true, (40033/250000)⟩, ⟨149, true, (26119/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 23, 24, 25, 26, 27, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [32, 1, 56], ⟨347, false, (525729/1000000)⟩⟩, ⟨.polynomial 55, [2, 18, 42], ⟨39, true, (85901/200000)⟩⟩, ⟨.polynomial 51, [2, 19, 35], ⟨69, true, (67271/200000)⟩⟩, ⟨.polynomial 38, [50, 46, 8], ⟨349, true, (379551/1000000)⟩⟩, ⟨.polynomial 39, [6, 48, 18], ⟨138, true, (86949/250000)⟩⟩, ⟨.polynomial 40, [24, 46, 8], ⟨139, true, (202191/500000)⟩⟩, ⟨.polynomial 42, [12, 26, 41], ⟨148, true, (374101/1000000)⟩⟩, ⟨.polynomial 43, [11, 10, 40], ⟨169, true, (13567/40000)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (13567/40000)⟩, ⟨148, true, (374101/1000000)⟩, ⟨139, true, (202191/500000)⟩, ⟨138, true, (86949/250000)⟩, ⟨349, true, (379551/1000000)⟩, ⟨69, true, (67271/200000)⟩, ⟨39, true, (85901/200000)⟩, ⟨347, false, (525729/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [43, 11, 26], ⟨189, true, (367403/1000000)⟩⟩, ⟨.polynomial 5, [66, 54, 10, 56, 8], ⟨36, true, (16179/100000)⟩⟩, ⟨.polynomial 45, [49, 31, 48, 3, 32], ⟨489, true, (38347/250000)⟩⟩, ⟨.polynomial 52, [69, 5, 64, 34, 40], ⟨13, true, (110417/1000000)⟩⟩, ⟨.polynomial 58, [70, 3, 65, 28, 41], ⟨18, true, (116349/1000000)⟩⟩, ⟨.polynomial 8, [1, 34, 66, 61, 38], ⟨14, true, (114437/1000000)⟩⟩, ⟨.polynomial 9, [62, 50, 8, 54, 40], ⟨149, true, (130617/1000000)⟩⟩, ⟨.polynomial 53, [71, 57, 28, 24, 22], ⟨478, true, (160851/1000000)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (160851/1000000)⟩, ⟨149, true, (130617/1000000)⟩, ⟨14, true, (114437/1000000)⟩, ⟨18, true, (116349/1000000)⟩, ⟨13, true, (110417/1000000)⟩, ⟨489, true, (38347/250000)⟩, ⟨36, true, (16179/100000)⟩, ⟨189, true, (367403/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 11, [51, 73, 58, 2, 11, 72, 46], ⟨137, true, (171071/1000000)⟩⟩, ⟨.polynomial 12, [59, 32, 25, 73, 58, 28, 49], ⟨789, true, (67217/500000)⟩⟩, ⟨.polynomial 46, [3, 19, 12, 74, 14, 72, 46], ⟨79, true, (116053/1000000)⟩⟩, ⟨.polynomial 13, [66, 32, 64, 30, 28, 71, 50], ⟨467, true, (68857/500000)⟩⟩, ⟨.polynomial 57, [66, 78, 31, 43, 32, 69, 52], ⟨128, true, (353319/1000000)⟩⟩, ⟨.polynomial 54, [73, 17, 31, 68, 18, 67, 53], ⟨689, true, (121451/1000000)⟩⟩, ⟨.polynomial 56, [79, 58, 18, 77, 20, 62, 48], ⟨49, true, (174429/1000000)⟩⟩, ⟨.polynomial 20, [71, 75, 9, 67, 11, 60, 55], ⟨168, true, (101811/1000000)⟩⟩]
def state34 : List Endpoint := [⟨168, true, (101811/1000000)⟩, ⟨49, true, (174429/1000000)⟩, ⟨689, true, (121451/1000000)⟩, ⟨128, true, (353319/1000000)⟩, ⟨467, true, (68857/500000)⟩, ⟨79, true, (116053/1000000)⟩, ⟨789, true, (67217/500000)⟩, ⟨137, true, (171071/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 21, [81, 59, 10, 66, 12, 8, 52], ⟨78, true, (65163/500000)⟩⟩, ⟨.polynomial 48, [57, 15, 72], ⟨46, false, (29227/50000)⟩⟩, ⟨.polynomial 23, [16, 78, 70], ⟨38, true, (34779/100000)⟩⟩, ⟨.polynomial 49, [83, 27, 7], ⟨46, true, (71633/200000)⟩⟩, ⟨.polynomial 24, [84, 3, 12], ⟨48, true, (384177/1000000)⟩⟩, ⟨.polynomial 27, [76, 74, 9], ⟨347, true, (161857/500000)⟩⟩, ⟨.polynomial 50, [74, 73, 8], ⟨389, true, (307451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [63, 1, 87, 32, 63], ⟨37, false, (52827/125000)⟩⟩]
def state35 : List Endpoint := [⟨37, false, (52827/125000)⟩, ⟨389, true, (307451/1000000)⟩, ⟨347, true, (161857/500000)⟩, ⟨48, true, (384177/1000000)⟩, ⟨46, true, (71633/200000)⟩, ⟨38, true, (34779/100000)⟩, ⟨46, false, (29227/50000)⟩, ⟨78, true, (65163/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 3,8, true⟩, [64, 2, 88, 33, 63, 59], ⟨378, false, (450483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [65, 3, 89, 34, 19, 81], ⟨147, true, (121033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [65, 78, 86, 24, 11, 30, 23], ⟨469, true, (194067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 79, 87, 25, 89, 18, 70], ⟨167, true, (105847/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [10, 16, 36, 92, 89, 21, 28], ⟨179, true, (8773/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [36, 17, 82, 84, 85, 20], ⟨136, true, (38257/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [5, 72, 82, 83, 26, 92, 25], ⟨16, true, (20283/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [63, 74, 23, 5, 96, 27, 12], ⟨37, true, (27581/125000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (27581/125000)⟩, ⟨16, true, (20283/200000)⟩, ⟨136, true, (38257/250000)⟩, ⟨179, true, (8773/62500)⟩, ⟨167, true, (105847/1000000)⟩, ⟨469, true, (194067/1000000)⟩, ⟨147, true, (121033/1000000)⟩, ⟨378, false, (450483/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨37, true, (27581/125000)⟩, ⟨16, true, (20283/200000)⟩, ⟨136, true, (38257/250000)⟩, ⟨179, true, (8773/62500)⟩, ⟨167, true, (105847/1000000)⟩, ⟨469, true, (194067/1000000)⟩, ⟨147, true, (121033/1000000)⟩, ⟨37, false, (52827/125000)⟩, ⟨389, true, (307451/1000000)⟩, ⟨347, true, (161857/500000)⟩, ⟨48, true, (384177/1000000)⟩, ⟨46, true, (71633/200000)⟩, ⟨38, true, (34779/100000)⟩, ⟨78, true, (65163/500000)⟩, ⟨168, true, (101811/1000000)⟩, ⟨49, true, (174429/1000000)⟩, ⟨128, true, (353319/1000000)⟩, ⟨79, true, (116053/1000000)⟩, ⟨789, true, (67217/500000)⟩, ⟨137, true, (171071/1000000)⟩, ⟨478, true, (160851/1000000)⟩, ⟨149, true, (130617/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 25, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [24, 35, 20, 6, 11, 1, 52], ⟨67, true, (127547/1000000)⟩⟩, ⟨.polynomial 0, [33, 1, 57], ⟨347, false, (262841/500000)⟩⟩, ⟨.polynomial 55, [2, 19, 43], ⟨39, true, (429701/1000000)⟩⟩, ⟨.polynomial 38, [50, 46, 8], ⟨349, true, (380067/1000000)⟩⟩, ⟨.polynomial 39, [6, 48, 18], ⟨138, true, (347839/1000000)⟩⟩, ⟨.polynomial 40, [24, 46, 8], ⟨139, true, (404439/1000000)⟩⟩, ⟨.polynomial 42, [12, 26, 41], ⟨148, true, (93721/250000)⟩⟩, ⟨.polynomial 43, [11, 10, 40], ⟨169, true, (67843/200000)⟩⟩]
def state37 : List Endpoint := [⟨169, true, (67843/200000)⟩, ⟨148, true, (93721/250000)⟩, ⟨139, true, (404439/1000000)⟩, ⟨138, true, (347839/1000000)⟩, ⟨349, true, (380067/1000000)⟩, ⟨39, true, (429701/1000000)⟩, ⟨347, false, (262841/500000)⟩, ⟨67, true, (127547/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [43, 11, 26], ⟨189, true, (183901/500000)⟩⟩, ⟨.polynomial 5, [66, 54, 9, 56, 7], ⟨36, true, (161813/1000000)⟩⟩, ⟨.polynomial 45, [49, 31, 48, 3, 32], ⟨489, true, (4801/31250)⟩⟩, ⟨.polynomial 52, [69, 5, 64, 34, 40], ⟨13, true, (110427/1000000)⟩⟩, ⟨.polynomial 58, [70, 3, 65, 28, 41], ⟨18, true, (23303/200000)⟩⟩, ⟨.polynomial 8, [1, 34, 66, 61, 38], ⟨14, true, (57221/500000)⟩⟩, ⟨.polynomial 9, [62, 50, 8, 54, 40], ⟨149, true, (209/1600)⟩⟩, ⟨.polynomial 53, [71, 57, 28, 24, 22], ⟨478, true, (80611/500000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (80611/500000)⟩, ⟨149, true, (209/1600)⟩, ⟨14, true, (57221/500000)⟩, ⟨18, true, (23303/200000)⟩, ⟨13, true, (110427/1000000)⟩, ⟨489, true, (4801/31250)⟩, ⟨36, true, (161813/1000000)⟩, ⟨189, true, (183901/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [51, 73, 58, 2, 11, 72, 46], ⟨137, true, (85539/500000)⟩⟩, ⟨.polynomial 12, [59, 32, 25, 73, 58, 27, 49], ⟨789, true, (26923/200000)⟩⟩, ⟨.polynomial 46, [3, 18, 12, 74, 14, 72, 46], ⟨79, true, (116123/1000000)⟩⟩, ⟨.polynomial 13, [66, 32, 64, 29, 28, 71, 50], ⟨467, true, (8621/62500)⟩⟩, ⟨.polynomial 57, [66, 78, 30, 43, 32, 69, 52], ⟨128, true, (353627/1000000)⟩⟩, ⟨.polynomial 56, [78, 57, 17, 76, 18, 61, 47], ⟨49, true, (10907/62500)⟩⟩, ⟨.polynomial 20, [70, 74, 8, 66, 10, 59, 54], ⟨168, true, (101813/1000000)⟩⟩, ⟨.polynomial 21, [80, 58, 9, 65, 11, 7, 51], ⟨78, true, (16297/125000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (16297/125000)⟩, ⟨168, true, (101813/1000000)⟩, ⟨49, true, (10907/62500)⟩, ⟨128, true, (353627/1000000)⟩, ⟨467, true, (8621/62500)⟩, ⟨79, true, (116123/1000000)⟩, ⟨789, true, (26923/200000)⟩, ⟨137, true, (85539/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [56, 14, 71], ⟨46, false, (584517/1000000)⟩⟩, ⟨.polynomial 23, [15, 77, 69], ⟨38, true, (347813/1000000)⟩⟩, ⟨.polynomial 49, [82, 25, 6], ⟨46, true, (358483/1000000)⟩⟩, ⟨.polynomial 24, [83, 3, 11], ⟨48, true, (192299/500000)⟩⟩, ⟨.polynomial 26, [4, 9, 10], ⟨89, true, (190557/500000)⟩⟩, ⟨.polynomial 27, [76, 74, 9], ⟨347, true, (10123/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [62, 0, 86, 30, 62], ⟨37, false, (211197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,8, true⟩, [63, 1, 87, 31, 62, 58], ⟨378, false, (56309/125000)⟩⟩]
def state40 : List Endpoint := [⟨378, false, (56309/125000)⟩, ⟨37, false, (211197/500000)⟩, ⟨347, true, (10123/31250)⟩, ⟨89, true, (190557/500000)⟩, ⟨48, true, (192299/500000)⟩, ⟨46, true, (358483/1000000)⟩, ⟨38, true, (347813/1000000)⟩, ⟨46, false, (584517/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [64, 2, 88, 32, 18, 80], ⟨147, true, (24213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [64, 77, 85, 23, 11, 29, 22], ⟨469, true, (194329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 78, 86, 24, 88, 17, 69], ⟨167, true, (13231/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [10, 15, 34, 91, 88, 20, 27], ⟨179, true, (4387/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [34, 16, 81, 83, 84, 19], ⟨136, true, (153043/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [5, 71, 81, 82, 25, 91, 24], ⟨16, true, (25363/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [62, 73, 22, 5, 95, 26, 12], ⟨37, true, (220669/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [63, 74, 23, 6, 12, 1, 91], ⟨67, true, (63799/500000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (63799/500000)⟩, ⟨37, true, (220669/1000000)⟩, ⟨16, true, (25363/250000)⟩, ⟨136, true, (153043/1000000)⟩, ⟨179, true, (4387/31250)⟩, ⟨167, true, (13231/125000)⟩, ⟨469, true, (194329/1000000)⟩, ⟨147, true, (24213/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨67, true, (63799/500000)⟩, ⟨37, true, (220669/1000000)⟩, ⟨136, true, (153043/1000000)⟩, ⟨179, true, (4387/31250)⟩, ⟨167, true, (13231/125000)⟩, ⟨469, true, (194329/1000000)⟩, ⟨37, false, (211197/500000)⟩, ⟨347, true, (10123/31250)⟩, ⟨89, true, (190557/500000)⟩, ⟨48, true, (192299/500000)⟩, ⟨78, true, (16297/125000)⟩, ⟨168, true, (101813/1000000)⟩, ⟨128, true, (353627/1000000)⟩, ⟨79, true, (116123/1000000)⟩, ⟨789, true, (26923/200000)⟩, ⟨137, true, (85539/500000)⟩, ⟨149, true, (209/1600)⟩, ⟨123, true, (279/1000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 19, 21, 22, 23, 25, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 0, [26, 1, 48], ⟨347, false, (525661/1000000)⟩⟩, ⟨.polynomial 55, [2, 14, 35], ⟨39, true, (13431/31250)⟩⟩, ⟨.polynomial 51, [2, 15, 29], ⟨69, true, (336721/1000000)⟩⟩, ⟨.polynomial 38, [43, 39, 8], ⟨349, true, (380329/1000000)⟩⟩, ⟨.polynomial 39, [6, 41, 15], ⟨138, true, (21741/62500)⟩⟩, ⟨.polynomial 40, [20, 39, 8], ⟨139, true, (202231/500000)⟩⟩, ⟨.polynomial 43, [10, 9, 33], ⟨169, true, (10601/31250)⟩⟩, ⟨.polynomial 44, [36, 10, 21], ⟨189, true, (367999/1000000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (367999/1000000)⟩, ⟨169, true, (10601/31250)⟩, ⟨139, true, (202231/500000)⟩, ⟨138, true, (21741/62500)⟩, ⟨349, true, (380329/1000000)⟩, ⟨69, true, (336721/1000000)⟩, ⟨39, true, (13431/31250)⟩, ⟨347, false, (525661/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 5, [57, 46, 9, 48, 7], ⟨36, true, (161823/1000000)⟩⟩, ⟨.polynomial 52, [59, 3, 54, 26, 32], ⟨13, true, (11043/100000)⟩⟩, ⟨.polynomial 58, [60, 2, 55, 22, 33], ⟨18, true, (116597/1000000)⟩⟩, ⟨.polynomial 8, [1, 27, 56, 52, 30], ⟨14, true, (28611/250000)⟩⟩, ⟨.polynomial 9, [53, 42, 6, 45, 32], ⟨149, true, (32657/250000)⟩⟩, ⟨.polynomial 53, [61, 48, 23, 20, 19], ⟨478, true, (80707/500000)⟩⟩, ⟨.polynomial 11, [43, 63, 49, 2, 9, 62, 38], ⟨137, true, (171081/1000000)⟩⟩, ⟨.polynomial 13, [55, 25, 53, 24, 22, 59, 40], ⟨467, true, (2761/20000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (2761/20000)⟩, ⟨137, true, (171081/1000000)⟩, ⟨478, true, (80707/500000)⟩, ⟨149, true, (32657/250000)⟩, ⟨14, true, (28611/250000)⟩, ⟨18, true, (116597/1000000)⟩, ⟨13, true, (11043/100000)⟩, ⟨36, true, (161823/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [60, 12, 24, 56, 13, 55, 42], ⟨689, true, (121679/1000000)⟩⟩, ⟨.polynomial 56, [66, 47, 13, 64, 15, 50, 37], ⟨49, true, (21819/125000)⟩⟩, ⟨.polynomial 21, [67, 47, 6, 53, 8, 4, 40], ⟨78, true, (65201/500000)⟩⟩, ⟨.polynomial 48, [45, 10, 59], ⟨46, false, (584507/1000000)⟩⟩, ⟨.polynomial 23, [11, 64, 57], ⟨38, true, (347823/1000000)⟩⟩, ⟨.polynomial 49, [69, 21, 5], ⟨46, true, (44831/125000)⟩⟩, ⟨.polynomial 24, [70, 3, 8], ⟨48, true, (24051/62500)⟩⟩, ⟨.polynomial 27, [63, 61, 7], ⟨347, true, (6481/20000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (6481/20000)⟩, ⟨48, true, (24051/62500)⟩, ⟨46, true, (44831/125000)⟩, ⟨38, true, (347823/1000000)⟩, ⟨46, false, (584507/1000000)⟩, ⟨78, true, (65201/500000)⟩, ⟨49, true, (21819/125000)⟩, ⟨689, true, (121679/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [61, 60, 7], ⟨389, true, (307679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [51, 1, 73, 26, 51], ⟨37, false, (10557/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,8, true⟩, [52, 2, 74, 27, 51, 47], ⟨378, false, (450467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [53, 3, 75, 28, 15, 68], ⟨147, true, (121081/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [8, 12, 28, 76, 73, 15, 21], ⟨179, true, (140391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [28, 13, 67, 69, 70, 14], ⟨136, true, (3061/20000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [3, 58, 67, 68, 20, 76, 19], ⟨16, true, (10147/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [49, 60, 17, 3, 80, 21, 10], ⟨37, true, (110339/500000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (110339/500000)⟩, ⟨16, true, (10147/100000)⟩, ⟨136, true, (3061/20000)⟩, ⟨179, true, (140391/1000000)⟩, ⟨147, true, (121081/1000000)⟩, ⟨378, false, (450467/1000000)⟩, ⟨37, false, (10557/25000)⟩, ⟨389, true, (307679/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨37, true, (110339/500000)⟩, ⟨16, true, (10147/100000)⟩, ⟨136, true, (3061/20000)⟩, ⟨179, true, (140391/1000000)⟩, ⟨147, true, (121081/1000000)⟩, ⟨37, false, (10557/25000)⟩, ⟨389, true, (307679/1000000)⟩, ⟨347, true, (6481/20000)⟩, ⟨48, true, (24051/62500)⟩, ⟨46, true, (44831/125000)⟩, ⟨78, true, (65201/500000)⟩, ⟨49, true, (21819/125000)⟩, ⟨137, true, (171081/1000000)⟩, ⟨478, true, (80707/500000)⟩, ⟨149, true, (32657/250000)⟩, ⟨167, true, (13231/125000)⟩, ⟨168, true, (101813/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 36, 43, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [18, 27, 13, 4, 9, 1, 42], ⟨67, true, (1021/8000)⟩⟩, ⟨.polynomial 0, [26, 1, 46], ⟨347, false, (131413/250000)⟩⟩, ⟨.polynomial 39, [4, 37, 18], ⟨138, true, (347863/1000000)⟩⟩, ⟨.polynomial 40, [15, 35, 6], ⟨139, true, (50559/125000)⟩⟩, ⟨.polynomial 5, [50, 40, 4, 42, 2], ⟨36, true, (161827/1000000)⟩⟩, ⟨.polynomial 52, [52, 1, 48, 22, 27], ⟨13, true, (3451/31250)⟩⟩, ⟨.polynomial 8, [0, 20, 49, 45, 25], ⟨14, true, (22889/200000)⟩⟩, ⟨.polynomial 9, [46, 35, 3, 38, 27], ⟨149, true, (13063/100000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (13063/100000)⟩, ⟨14, true, (22889/200000)⟩, ⟨13, true, (3451/31250)⟩, ⟨36, true, (161827/1000000)⟩, ⟨139, true, (50559/125000)⟩, ⟨138, true, (347863/1000000)⟩, ⟨347, false, (131413/250000)⟩, ⟨67, true, (1021/8000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 53, [53, 41, 18, 15, 13], ⟨478, true, (161513/1000000)⟩⟩, ⟨.polynomial 11, [36, 55, 42, 2, 6, 54, 32], ⟨137, true, (85541/500000)⟩⟩, ⟨.polynomial 12, [43, 21, 16, 55, 42, 18, 35], ⟨789, true, (4211/31250)⟩⟩, ⟨.polynomial 13, [49, 21, 47, 19, 18, 53, 35], ⟨467, true, (138109/1000000)⟩⟩, ⟨.polynomial 21, [58, 39, 5, 45, 6, 3, 33], ⟨78, true, (26083/200000)⟩⟩, ⟨.polynomial 23, [8, 55, 48], ⟨38, true, (347827/1000000)⟩⟩, ⟨.polynomial 49, [59, 13, 2], ⟨46, true, (179367/500000)⟩⟩, ⟨.polynomial 24, [60, 2, 6], ⟨48, true, (12029/31250)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (12029/31250)⟩, ⟨46, true, (179367/500000)⟩, ⟨38, true, (347827/1000000)⟩, ⟨78, true, (26083/200000)⟩, ⟨467, true, (138109/1000000)⟩, ⟨789, true, (4211/31250)⟩, ⟨137, true, (85541/500000)⟩, ⟨478, true, (161513/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [54, 52, 4], ⟨347, true, (324109/1000000)⟩⟩, ⟨.polynomial 29, [7, 49, 20], ⟨139, true, (404473/1000000)⟩⟩, ⟨.polynomial 59, [22, 6, 33], ⟨146, true, (182519/500000)⟩⟩, ⟨.polynomial 60, [46, 22, 8], ⟨189, true, (368143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [45, 3, 65, 20, 13, 59], ⟨147, true, (12109/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 56, 63, 16, 65, 11, 48], ⟨167, true, (105849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [20, 10, 58, 60, 61, 12], ⟨136, true, (153053/1000000)⟩⟩]
def state48 : List Endpoint := [⟨136, true, (153053/1000000)⟩, ⟨167, true, (105849/1000000)⟩, ⟨147, true, (12109/100000)⟩, ⟨189, true, (368143/1000000)⟩, ⟨146, true, (182519/500000)⟩, ⟨139, true, (404473/1000000)⟩, ⟨347, true, (324109/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-347827/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-12029/31250),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-324109/1000000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-182519/500000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-12109/100000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-179367/500000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-404473/1000000),[])]
def factor31 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor32 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-368143/1000000),[])]
def factor33 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-13063/100000),[])]
def factor34 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-153053/1000000),[])]
def factor36 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor37 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-85541/500000),[])]
def factor39 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-161827/1000000),[])]
def factor40 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation43
def factor43 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
def factor44 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-105849/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (347827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((347827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (12029/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((12029/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (324109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((324109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (182519/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((182519/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (12109/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((12109/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (179367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((179367/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (404473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((404473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (368143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((368143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (13063/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((13063/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (153053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((153053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (85541/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((85541/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (161827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((161827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation43.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation43.rel.index facts true).getD [] = (CoordinateRelation43.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.rel.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (105849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((105849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((217303/500000),(54837/100000)), ((262361/1000000),(93131/250000)), ((359281/500000),(823683/1000000)), ((359281/500000),(789079/1000000)), ((359281/500000),(823683/1000000)), ((359281/500000),(789079/1000000)), ((302871/500000),(6511/8000)), ((146577/1000000),(387679/1000000)), ((417807/1000000),(122691/250000)), ((71363/125000),(606911/1000000)), ((459801/500000),1), ((130811/500000),(164211/500000)), ((262361/1000000),(246619/500000)), ((898677/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((32027/62500),(87523/100000)), ((355343/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((49259/125000),(53349/62500)), ((24743/200000),(296653/500000)), ((31/251),(692847/1000000)), ((313149/1000000),(156699/200000)), ((10882/15625),1), ((131123/1000000),(491567/1000000)), ((31/251),(31657/55000)), ((10882/15625),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(131123/1000000)⟩, ⟨1,3,true,(355343/500000)⟩, ⟨2,11,false,(491567/1000000)⟩, ⟨3,1,false,(558181/1000000)⟩, ⟨4,2,false,(87523/100000)⟩, ⟨5,7,true,(24743/200000)⟩, ⟨6,6,false,(87523/100000)⟩, ⟨7,6,false,(53349/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((32027/62500),(87523/100000)), ((355343/500000),(220/251)), ((13009/25000),(220/251)), ((355343/500000),(220/251)), ((394961/1000000),(53349/62500)), ((24743/200000),(224737/500000)), ((31/251),(616983/1000000)), ((313149/1000000),(8353/12500)), ((10882/15625),1), ((131123/1000000),(491567/1000000)), ((31/251),(31657/55000)), ((10882/15625),1)]
def cutGroup1 : List Cut := [⟨8,8,false,(616983/1000000)⟩, ⟨9,7,false,(511457/1000000)⟩, ⟨10,9,false,(151081/200000)⟩, ⟨11,7,false,(236851/500000)⟩, ⟨12,9,false,(8353/12500)⟩, ⟨13,7,false,(224737/500000)⟩, ⟨14,6,true,(394961/1000000)⟩, ⟨15,5,true,(355343/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24743/200000),(31657/55000)), ((15447/125000),(558181/1000000)), ((13009/25000),(87523/100000)), ((355343/500000),(175257/200000)), ((13009/25000),(87523/100000)), ((355343/500000),(175257/200000)), ((394961/1000000),(53349/62500)), ((24743/200000),(224737/500000)), ((31/251),(616983/1000000)), ((313149/1000000),(8353/12500)), ((10882/15625),1), ((131123/1000000),(491567/1000000)), ((15447/125000),(27689/50000)), ((10882/15625),1)]
def cutGroup2 : List Cut := [⟨16,2,true,(13009/25000)⟩, ⟨16,4,false,(87523/100000)⟩, ⟨17,0,true,(24743/200000)⟩, ⟨18,3,false,(175257/200000)⟩, ⟨18,12,false,(27689/50000)⟩, ⟨19,5,false,(175257/200000)⟩, ⟨20,12,true,(15447/125000)⟩, ⟨21,1,true,(15447/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24743/200000),(574969/1000000)), ((15447/125000),(4683/10000)), ((13009/25000),(87523/100000)), ((355343/500000),(87523/100000)), ((355343/500000),(87523/100000)), ((355343/500000),(175257/200000)), ((423849/1000000),(53349/62500)), ((24743/200000),(224737/500000)), ((31/251),(616983/1000000)), ((377/1000),(8353/12500)), ((89887/125000),1), ((131123/1000000),(491567/1000000)), ((15447/125000),(27689/50000)), ((89887/125000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(87523/100000)⟩, ⟨22,4,true,(355343/500000)⟩, ⟨23,0,false,(574969/1000000)⟩, ⟨24,1,false,(4683/10000)⟩, ⟨25,6,true,(423849/1000000)⟩, ⟨26,9,true,(377/1000)⟩, ⟨27,10,true,(89887/125000)⟩, ⟨27,13,true,(89887/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123727/1000000),(574969/1000000)), ((15447/125000),(4683/10000)), ((355343/500000),(849969/1000000)), ((88871/125000),(87523/100000)), ((355343/500000),(87523/100000)), ((355343/500000),(175257/200000)), ((423849/1000000),(53349/62500)), ((24743/200000),(224737/500000)), ((31/251),(616983/1000000)), ((377/1000),(8353/12500)), ((450677/500000),1), ((255359/1000000),(245151/500000)), ((44623/200000),(27689/50000)), ((89887/125000),1)]
def cutGroup4 : List Cut := [⟨28,2,true,(355343/500000)⟩, ⟨29,0,true,(123727/1000000)⟩, ⟨0,11,true,(255359/1000000)⟩, ⟨1,3,true,(88871/125000)⟩, ⟨2,11,false,(245151/500000)⟩, ⟨4,2,false,(849969/1000000)⟩, ⟨4,10,true,(450677/500000)⟩, ⟨30,12,true,(44623/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123727/1000000),(574969/1000000)), ((15447/125000),(4683/10000)), ((355343/500000),(849969/1000000)), ((88871/125000),(87523/100000)), ((355343/500000),(34793/40000)), ((355343/500000),(214049/250000)), ((423849/1000000),(53349/62500)), ((128029/1000000),(224737/500000)), ((31/251),(616983/1000000)), ((377/1000),(8353/12500)), ((450677/500000),1), ((255359/1000000),(245151/500000)), ((44623/200000),(4387/8000)), ((445907/500000),1)]
def cutGroup5 : List Cut := [⟨30,13,true,(2261/3125)⟩, ⟨31,4,false,(34793/40000)⟩, ⟨32,13,true,(413339/500000)⟩, ⟨33,13,true,(420689/500000)⟩, ⟨34,5,false,(214049/250000)⟩, ⟨34,12,false,(4387/8000)⟩, ⟨34,13,true,(445907/500000)⟩, ⟨5,7,true,(128029/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123727/1000000),(574969/1000000)), ((15447/125000),(4683/10000)), ((355343/500000),(849969/1000000)), ((88871/125000),(87523/100000)), ((355343/500000),(34793/40000)), ((355343/500000),(214049/250000)), ((476571/1000000),(20519/25000)), ((128029/1000000),(224737/500000)), ((283173/1000000),(13399/25000)), ((415453/1000000),(642897/1000000)), ((450677/500000),1), ((255359/1000000),(245151/500000)), ((44623/200000),(4387/8000)), ((445907/500000),1)]
def cutGroup6 : List Cut := [⟨6,6,false,(849969/1000000)⟩, ⟨35,6,true,(476571/1000000)⟩, ⟨7,6,false,(20519/25000)⟩, ⟨36,8,false,(13399/25000)⟩, ⟨37,8,true,(126967/1000000)⟩, ⟨38,8,true,(283173/1000000)⟩, ⟨38,9,true,(415453/1000000)⟩, ⟨12,9,false,(642897/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123727/1000000),(574969/1000000)), ((15447/125000),(4683/10000)), ((355343/500000),(849969/1000000)), ((88871/125000),(214049/250000)), ((355343/500000),(34793/40000)), ((88871/125000),(214049/250000)), ((286763/500000),(20519/25000)), ((138651/1000000),(22081/50000)), ((169221/500000),(13399/25000)), ((543119/1000000),(642897/1000000)), ((450677/500000),1), ((255359/1000000),(211581/500000)), ((44623/200000),(4387/8000)), ((445907/500000),1)]
def cutGroup7 : List Cut := [⟨13,7,false,(22081/50000)⟩, ⟨39,7,true,(138651/1000000)⟩, ⟨14,6,true,(286763/500000)⟩, ⟨40,8,true,(169221/500000)⟩, ⟨40,9,true,(543119/1000000)⟩, ⟨40,11,false,(211581/500000)⟩, ⟨15,3,false,(214049/250000)⟩, ⟨15,5,true,(88871/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128029/1000000),(574969/1000000)), ((128723/1000000),(4683/10000)), ((355343/500000),(26413/31250)), ((88871/125000),(850507/1000000)), ((355343/500000),(26413/31250)), ((88871/125000),(850507/1000000)), ((286763/500000),(20519/25000)), ((138651/1000000),(22081/50000)), ((169221/500000),(13399/25000)), ((543119/1000000),(642897/1000000)), ((450677/500000),1), ((255359/1000000),(211581/500000)), ((44623/200000),(523453/1000000)), ((445907/500000),1)]
def cutGroup8 : List Cut := [⟨16,4,false,(849969/1000000)⟩, ⟨17,0,true,(128029/1000000)⟩, ⟨41,2,false,(26413/31250)⟩, ⟨42,4,false,(26413/31250)⟩, ⟨18,3,false,(850507/1000000)⟩, ⟨18,12,false,(523453/1000000)⟩, ⟨19,5,false,(850507/1000000)⟩, ⟨21,1,true,(128723/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64899/500000),(139969/250000)), ((129039/1000000),(105503/250000)), ((88871/125000),(26413/31250)), ((88871/125000),(26413/31250)), ((88871/125000),(26413/31250)), ((88871/125000),(850507/1000000)), ((286763/500000),(20519/25000)), ((138651/1000000),(22081/50000)), ((169221/500000),(528541/1000000)), ((543119/1000000),(642897/1000000)), ((450677/500000),1), ((255359/1000000),(211581/500000)), ((44623/200000),(523453/1000000)), ((445907/500000),1)]
def cutGroup9 : List Cut := [⟨22,3,false,(26413/31250)⟩, ⟨22,4,true,(88871/125000)⟩, ⟨23,0,false,(139969/250000)⟩, ⟨24,1,false,(105503/250000)⟩, ⟨43,8,false,(528541/1000000)⟩, ⟨28,2,true,(88871/125000)⟩, ⟨29,0,true,(64899/500000)⟩, ⟨44,1,true,(129039/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64899/500000),(139969/250000)), ((129039/1000000),(105503/250000)), ((88871/125000),(840643/1000000)), ((359281/500000),(26413/31250)), ((88871/125000),(26413/31250)), ((88871/125000),(84953/100000)), ((286763/500000),(6511/8000)), ((138651/1000000),(22081/50000)), ((169221/500000),(528541/1000000)), ((543119/1000000),(642897/1000000)), ((910463/1000000),1), ((130811/500000),(211581/500000)), ((45431/200000),(523453/1000000)), ((898677/1000000),1)]
def cutGroup10 : List Cut := [⟨0,11,true,(130811/500000)⟩, ⟨1,3,true,(359281/500000)⟩, ⟨4,2,false,(840643/1000000)⟩, ⟨4,10,true,(910463/1000000)⟩, ⟨30,12,true,(45431/200000)⟩, ⟨34,5,false,(84953/100000)⟩, ⟨34,13,true,(898677/1000000)⟩, ⟨7,6,false,(6511/8000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((217303/500000),(139969/250000)), ((129039/1000000),(105503/250000)), ((88871/125000),(840643/1000000)), ((359281/500000),(26413/31250)), ((88871/125000),(26413/31250)), ((88871/125000),(84953/100000)), ((579293/1000000),(6511/8000)), ((146577/1000000),(387679/1000000)), ((169221/500000),(122691/250000)), ((543119/1000000),(606911/1000000)), ((910463/1000000),1), ((130811/500000),(211581/500000)), ((45431/200000),(523453/1000000)), ((898677/1000000),1)]
def cutGroup11 : List Cut := [⟨36,8,false,(122691/250000)⟩, ⟨45,6,true,(579293/1000000)⟩, ⟨46,7,false,(211161/500000)⟩, ⟨47,7,false,(51867/125000)⟩, ⟨12,0,true,(217303/500000)⟩, ⟨12,9,false,(606911/1000000)⟩, ⟨13,7,false,(387679/1000000)⟩, ⟨39,7,true,(146577/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((217303/500000),(139969/250000)), ((129039/1000000),(105503/250000)), ((88871/125000),(840643/1000000)), ((359281/500000),(789079/1000000)), ((88871/125000),(840643/1000000)), ((359281/500000),(789079/1000000)), ((302871/500000),(6511/8000)), ((146577/1000000),(387679/1000000)), ((417807/1000000),(122691/250000)), ((71363/125000),(606911/1000000)), ((910463/1000000),1), ((130811/500000),(164211/500000)), ((45431/200000),(523453/1000000)), ((898677/1000000),1)]
def cutGroup12 : List Cut := [⟨14,6,true,(302871/500000)⟩, ⟨40,5,false,(789079/1000000)⟩, ⟨40,8,true,(417807/1000000)⟩, ⟨40,9,true,(71363/125000)⟩, ⟨40,11,false,(164211/500000)⟩, ⟨15,3,false,(789079/1000000)⟩, ⟨15,5,true,(359281/500000)⟩, ⟨16,4,false,(840643/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((217303/500000),(54837/100000)), ((262361/1000000),(93131/250000)), ((88871/125000),(823683/1000000)), ((359281/500000),(789079/1000000)), ((359281/500000),(823683/1000000)), ((359281/500000),(789079/1000000)), ((302871/500000),(6511/8000)), ((146577/1000000),(387679/1000000)), ((417807/1000000),(122691/250000)), ((71363/125000),(606911/1000000)), ((910463/1000000),1), ((130811/500000),(164211/500000)), ((262361/1000000),(246619/500000)), ((898677/1000000),1)]
def cutGroup13 : List Cut := [⟨41,2,false,(823683/1000000)⟩, ⟨42,4,false,(823683/1000000)⟩, ⟨18,12,false,(246619/500000)⟩, ⟨20,12,true,(262361/1000000)⟩, ⟨21,1,true,(262361/1000000)⟩, ⟨22,4,true,(359281/500000)⟩, ⟨23,0,false,(54837/100000)⟩, ⟨24,1,false,(93131/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨43,10,true,(459801/500000)⟩, ⟨28,2,true,(359281/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1220676921/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-122652450349/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-50870942849/200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1759658211/15625000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-108904738707/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-240893044819/1000000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-58313130039/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-4005496963/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-13886565179/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-122607042371/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((84792916851/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-8139468489/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17093525077/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((32567863863/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-113899/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((14431316373/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-201202835221/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-18515883393/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-26361995763/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-58002684451/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((33805686967/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((25709280801/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb23 := (Bracket.fact (3,9,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hm := p.domain.triangle_checked (t := (3,8,7)) (sg := true)
    (ps := [6]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 7 true
      [(1,[9, 10]), (-1,[2, 9]), (-1,[8, 11]), (1,[2, 11])] ((67395594157/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmmpm
