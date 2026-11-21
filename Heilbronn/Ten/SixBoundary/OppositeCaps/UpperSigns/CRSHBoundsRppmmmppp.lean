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

/-! The scalar contradiction of the CR/SH route BoundsRppmmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (3,5,7) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,4) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht3 (by rfl)
  let tb15 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (3,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb17 := (Bracket.fact (3,9,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb18 := (Bracket.fact (8,1,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (6,2,9) false) :: (Bracket.fact (3,5,7) true) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyTrace_sound (steps := [(⟨3,0,5,7,9⟩, Bracket.fact (3,5,7) true), (⟨6,0,2,3,9⟩, Bracket.fact (6,2,9) false)]) ht18 (by decide +kernel)
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1303301971/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11991/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (610669/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((610669/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1303301971/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (143839727/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((143839727/251000000))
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
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (128193024993/392187500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-128193024993/392187500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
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
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (6,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 54, 41], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [92, 82, 90, 84, 26], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [90, 81, 89, 84, 20], ⟨37, true, (116637/1000000)⟩⟩, ⟨.polynomial 3, [96, 67, 94, 72, 28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [95, 66, 93, 68, 29], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 5, [1, 61, 71, 63, 11], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [0, 48, 69, 64, 19], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 7, [1, 47, 71, 63, 16], ⟨248, true, (107961/1000000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (107961/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (116637/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨347, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [99, 66, 91, 4, 21], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [73, 38, 4, 50, 12], ⟨127, true, (121921/1000000)⟩⟩, ⟨.polynomial 10, [68, 46, 62, 55, 18], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [69, 40, 64, 52, 14], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [70, 85, 52, 98, 68, 89, 18], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 13, [62, 105, 85, 7, 98, 76, 25], ⟨36, true, (93531/1000000)⟩⟩, ⟨.polynomial 14, [94, 6, 87, 79, 92, 77, 39], ⟨568, true, (102913/1000000)⟩⟩, ⟨.polynomial 15, [92, 7, 88, 79, 13, 78, 40], ⟨168, true, (15623/125000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (15623/125000)⟩, ⟨568, true, (102913/1000000)⟩, ⟨36, true, (93531/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (121921/1000000)⟩, ⟨13, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 77, 86, 79, 88, 8, 41], ⟨689, true, (59431/500000)⟩⟩, ⟨.polynomial 17, [47, 11, 66, 81, 69, 80, 29], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 18, [82, 69, 60, 85, 81, 6, 17], ⟨126, true, (29447/200000)⟩⟩, ⟨.polynomial 19, [60, 65, 48, 74, 59, 66, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [68, 9, 66, 61, 67, 60, 29], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 21, [14, 50, 72, 61, 78, 5, 27], ⟨467, true, (25673/250000)⟩⟩, ⟨.polynomial 22, [15, 49, 71, 62, 77, 6, 28], ⟨469, true, (26359/200000)⟩⟩, ⟨.polynomial 23, [17, 54, 87, 74, 19, 1, 32], ⟨267, true, (48753/500000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (48753/500000)⟩, ⟨469, true, (26359/200000)⟩, ⟨467, true, (25673/250000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨136, true, (27513/200000)⟩, ⟨689, true, (59431/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 97, 107, 84, 115, 63, 49], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 25, [19, 55, 89, 74, 21, 2, 34], ⟨269, true, (123911/1000000)⟩⟩, ⟨.polynomial 26, [114, 55, 109, 74, 17, 6, 35], ⟨78, true, (27463/200000)⟩⟩, ⟨.polynomial 27, [86, 55, 72, 74, 85, 60, 35], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 28, [118, 15, 91], ⟨24, true, (164839/500000)⟩⟩, ⟨.polynomial 29, [15, 102, 79], ⟨38, true, (279531/1000000)⟩⟩, ⟨.polynomial 30, [112, 101, 2], ⟨49, true, (57169/200000)⟩⟩, ⟨.polynomial 31, [110, 4, 65], ⟨58, true, (64663/200000)⟩⟩]
def state3 : List Endpoint := [⟨58, true, (64663/200000)⟩, ⟨49, true, (57169/200000)⟩, ⟨38, true, (279531/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (27463/200000)⟩, ⟨269, true, (123911/1000000)⟩, ⟨168, true, (71839/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨58, true, (64663/200000)⟩, ⟨49, true, (57169/200000)⟩, ⟨38, true, (279531/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨78, true, (27463/200000)⟩, ⟨269, true, (123911/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (48753/500000)⟩, ⟨469, true, (26359/200000)⟩, ⟨467, true, (25673/250000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨136, true, (27513/200000)⟩, ⟨689, true, (59431/500000)⟩, ⟨568, true, (102913/1000000)⟩, ⟨36, true, (93531/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (121921/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨37, true, (116637/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 64, 67, 68, 69, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 88, 90, 91, 92, 95, 96, 97, 98, 100, 103, 104, 105, 106, 107, 108, 111, 114, 115, 116, 119, 121, 122, 123, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 78, 10], ⟨89, true, (162737/500000)⟩⟩, ⟨.polynomial 33, [35, 19, 61], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 34, [24, 70, 11], ⟨347, true, (303653/1000000)⟩⟩, ⟨.polynomial 35, [25, 69, 11], ⟨349, true, (83189/250000)⟩⟩, ⟨.polynomial 36, [37, 22, 62], ⟨357, false, (331661/500000)⟩⟩, ⟨.polynomial 37, [18, 72, 11], ⟨138, true, (374243/1000000)⟩⟩, ⟨.polynomial 38, [66, 17, 58], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 39, [93, 50], ⟨15, true, (24069/250000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (24069/250000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (374243/1000000)⟩, ⟨357, false, (331661/500000)⟩, ⟨349, true, (83189/250000)⟩, ⟨347, true, (303653/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (162737/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [73, 3], ⟨358, true, (49047/500000)⟩⟩, ⟨.polynomial 41, [6, 44], ⟨357, true, (80077/500000)⟩⟩, ⟨.polynomial 42, [3, 35], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 43, [34], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 44, [82], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 86, 30, 103, 62, 56], ⟨56, false, (594303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [64, 87, 31, 104, 61, 55], ⟨69, false, (331749/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 88, 32, 105, 17, 91, 84], ⟨368, true, (118141/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (118141/1000000)⟩, ⟨69, false, (331749/500000)⟩, ⟨56, false, (594303/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (80077/500000)⟩, ⟨358, true, (49047/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [64, 88, 96, 106, 99, 36, 68], ⟨167, true, (97693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [62, 1, 97, 33, 104, 88, 79], ⟨456, true, (68451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 2, 98, 34, 104, 88, 11], ⟨146, true, (350571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 3, 99, 35, 104, 16, 30], ⟨467, true, (130943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [65, 4, 100, 36, 21, 16, 9], ⟨469, true, (2193/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [65, 85, 99, 45, 108, 92, 82], ⟨457, true, (116989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [66, 86, 100, 46, 22, 13, 76], ⟨578, true, (119083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [66, 1, 107, 108, 73, 62], ⟨247, false, (118289/200000)⟩⟩]
def state6 : List Endpoint := [⟨247, false, (118289/200000)⟩, ⟨578, true, (119083/1000000)⟩, ⟨457, true, (116989/1000000)⟩, ⟨469, true, (2193/12500)⟩, ⟨467, true, (130943/1000000)⟩, ⟨146, true, (350571/1000000)⟩, ⟨456, true, (68451/500000)⟩, ⟨167, true, (97693/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [66, 84, 107, 109, 104, 83, 30], ⟨678, true, (99259/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 80, 106, 109, 107, 81, 78], ⟨179, true, (61053/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [66, 3, 30, 110, 71, 58], ⟨378, false, (3943/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [12, 78, 105, 108, 114, 9, 88], ⟨457, true, (15653/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [13, 79, 106, 109, 28, 43, 82], ⟨578, true, (126671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [67, 10, 41, 102, 76, 70, 111], ⟨69, false, (314531/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [68, 11, 42, 103, 53, 100], ⟨346, true, (116767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [69, 12, 43, 104, 19, 65], ⟨136, false, (389793/1000000)⟩⟩]
def state7 : List Endpoint := [⟨136, false, (389793/1000000)⟩, ⟨346, true, (116767/1000000)⟩, ⟨69, false, (314531/500000)⟩, ⟨578, true, (126671/1000000)⟩, ⟨457, true, (15653/125000)⟩, ⟨378, false, (3943/8000)⟩, ⟨179, true, (61053/500000)⟩, ⟨678, true, (99259/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 13, 44, 105, 108, 101, 26], ⟨368, true, (122841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [71, 14, 45, 106, 69, 60], ⟨169, false, (249197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [10, 14, 41, 107, 125, 120, 117], ⟨16, true, (7729/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [69, 95, 53, 32, 127, 38, 126], ⟨27, true, (2509/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [34, 16, 104, 5, 24, 110, 56], ⟨126, true, (12031/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [70, 95, 55, 27, 106, 99, 30], ⟨478, true, (65303/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 13, 5, 106, 130, 2, 127], ⟨26, true, (136183/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [67, 91, 1, 99, 42, 130, 128], ⟨27, true, (36301/250000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (36301/250000)⟩, ⟨26, true, (136183/1000000)⟩, ⟨478, true, (65303/500000)⟩, ⟨126, true, (12031/62500)⟩, ⟨27, true, (2509/20000)⟩, ⟨16, true, (7729/62500)⟩, ⟨169, false, (249197/500000)⟩, ⟨368, true, (122841/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (36301/250000)⟩, ⟨26, true, (136183/1000000)⟩, ⟨478, true, (65303/500000)⟩, ⟨126, true, (12031/62500)⟩, ⟨16, true, (7729/62500)⟩, ⟨169, false, (249197/500000)⟩, ⟨368, true, (122841/1000000)⟩, ⟨136, false, (389793/1000000)⟩, ⟨346, true, (116767/1000000)⟩, ⟨69, false, (314531/500000)⟩, ⟨578, true, (126671/1000000)⟩, ⟨457, true, (15653/125000)⟩, ⟨179, true, (61053/500000)⟩, ⟨678, true, (99259/1000000)⟩, ⟨247, false, (118289/200000)⟩, ⟨469, true, (2193/12500)⟩, ⟨467, true, (130943/1000000)⟩, ⟨146, true, (350571/1000000)⟩, ⟨167, true, (97693/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (97267/1000000)⟩, ⟨15, true, (24069/250000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (374243/1000000)⟩, ⟨89, true, (162737/500000)⟩, ⟨38, true, (279531/1000000)⟩, ⟨78, true, (27463/200000)⟩, ⟨269, true, (123911/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨689, true, (59431/500000)⟩, ⟨568, true, (102913/1000000)⟩, ⟨36, true, (93531/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 23, 27, 29, 32, 33, 34, 39, 42, 44, 45, 46, 50, 53, 54, 55, 56, 57, 59, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 128, 131, 132] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [41, 62, 2, 69, 77, 23], ⟨137, true, (4123/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 63, 11, 68, 93, 37, 26], ⟨37, true, (172377/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 63, 14, 20, 24, 70, 22], ⟨478, true, (1653/12500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [8, 64, 15, 21, 69, 35, 66], ⟨578, true, (16267/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [42, 33, 16, 66, 8, 90, 89], ⟨67, true, (61149/500000)⟩⟩, ⟨.polynomial 45, [6, 39, 84], ⟨24, true, (372861/1000000)⟩⟩, ⟨.polynomial 46, [39, 40, 14], ⟨34, true, (44247/125000)⟩⟩, ⟨.polynomial 47, [40, 93, 13], ⟨38, true, (77343/250000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (77343/250000)⟩, ⟨34, true, (44247/125000)⟩, ⟨24, true, (372861/1000000)⟩, ⟨67, true, (61149/500000)⟩, ⟨578, true, (16267/125000)⟩, ⟨478, true, (1653/12500)⟩, ⟨37, true, (172377/1000000)⟩, ⟨137, true, (4123/31250)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [6, 92, 81], ⟨39, true, (358377/1000000)⟩⟩, ⟨.polynomial 49, [99, 98, 20], ⟨45, true, (38903/125000)⟩⟩, ⟨.polynomial 50, [99, 5, 74], ⟨56, true, (154149/500000)⟩⟩, ⟨.polynomial 51, [100, 37, 7], ⟨58, true, (360451/1000000)⟩⟩, ⟨.polynomial 52, [7, 96, 73], ⟨69, true, (154149/500000)⟩⟩, ⟨.polynomial 53, [64, 92, 16], ⟨146, false, (590999/1000000)⟩⟩, ⟨.polynomial 54, [93, 41, 29], ⟨249, true, (392351/1000000)⟩⟩, ⟨.polynomial 55, [23, 90, 31], ⟨347, true, (34071/100000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (34071/100000)⟩, ⟨249, true, (392351/1000000)⟩, ⟨146, false, (590999/1000000)⟩, ⟨69, true, (154149/500000)⟩, ⟨58, true, (360451/1000000)⟩, ⟨56, true, (154149/500000)⟩, ⟨45, true, (38903/125000)⟩, ⟨39, true, (358377/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [24, 90, 31], ⟨349, true, (385207/1000000)⟩⟩, ⟨.polynomial 57, [47, 23, 45], ⟨138, true, (101021/250000)⟩⟩, ⟨.polynomial 58, [17, 91, 30], ⟨139, true, (173521/500000)⟩⟩, ⟨.polynomial 59, [94, 25, 32], ⟨378, true, (3151/10000)⟩⟩, ⟨.polynomial 60, [26, 94, 51], ⟨389, true, (334703/1000000)⟩⟩, ⟨.polynomial 61, [90, 18, 83], ⟨148, true, (1989/6250)⟩⟩, ⟨.polynomial 62, [89, 18, 84], ⟨158, true, (39517/125000)⟩⟩, ⟨.polynomial 63, [41, 35, 84], ⟨169, true, (312799/1000000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (312799/1000000)⟩, ⟨158, true, (39517/125000)⟩, ⟨148, true, (1989/6250)⟩, ⟨389, true, (334703/1000000)⟩, ⟨378, true, (3151/10000)⟩, ⟨139, true, (173521/500000)⟩, ⟨138, true, (101021/250000)⟩, ⟨349, true, (385207/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [118, 104, 117, 61, 84], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 64, [17, 99, 16, 31, 67], ⟨36, true, (105499/1000000)⟩⟩, ⟨.polynomial 5, [1, 102, 108, 103, 70], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 6, [0, 44, 106, 104, 78], ⟨346, true, (187/1600)⟩⟩, ⟨.polynomial 7, [1, 6, 108, 104, 75], ⟨248, true, (112887/1000000)⟩⟩, ⟨.polynomial 65, [100, 64, 99, 7, 48], ⟨489, true, (131047/1000000)⟩⟩, ⟨.polynomial 66, [20, 95, 51, 100, 49], ⟨59, true, (15481/125000)⟩⟩, ⟨.polynomial 67, [102, 96, 101, 8, 50], ⟨589, true, (24869/200000)⟩⟩]
def state12 : List Endpoint := [⟨589, true, (24869/200000)⟩, ⟨59, true, (15481/125000)⟩, ⟨489, true, (131047/1000000)⟩, ⟨248, true, (112887/1000000)⟩, ⟨346, true, (187/1600)⟩, ⟨234, true, (21621/200000)⟩, ⟨36, true, (105499/1000000)⟩, ⟨123, true, (108073/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨589, true, (24869/200000)⟩, ⟨59, true, (15481/125000)⟩, ⟨489, true, (131047/1000000)⟩, ⟨248, true, (112887/1000000)⟩, ⟨346, true, (187/1600)⟩, ⟨234, true, (21621/200000)⟩, ⟨36, true, (105499/1000000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨169, true, (312799/1000000)⟩, ⟨148, true, (1989/6250)⟩, ⟨389, true, (334703/1000000)⟩, ⟨378, true, (3151/10000)⟩, ⟨139, true, (173521/500000)⟩, ⟨138, true, (101021/250000)⟩, ⟨349, true, (385207/1000000)⟩, ⟨347, true, (34071/100000)⟩, ⟨249, true, (392351/1000000)⟩, ⟨146, false, (590999/1000000)⟩, ⟨69, true, (154149/500000)⟩, ⟨58, true, (360451/1000000)⟩, ⟨56, true, (154149/500000)⟩, ⟨45, true, (38903/125000)⟩, ⟨39, true, (358377/1000000)⟩, ⟨34, true, (44247/125000)⟩, ⟨24, true, (372861/1000000)⟩, ⟨67, true, (61149/500000)⟩, ⟨578, true, (16267/125000)⟩, ⟨37, true, (172377/1000000)⟩, ⟨27, true, (36301/250000)⟩, ⟨26, true, (136183/1000000)⟩, ⟨126, true, (12031/62500)⟩, ⟨16, true, (7729/62500)⟩, ⟨368, true, (122841/1000000)⟩, ⟨136, false, (389793/1000000)⟩, ⟨69, false, (314531/500000)⟩, ⟨247, false, (118289/200000)⟩, ⟨467, true, (130943/1000000)⟩, ⟨146, true, (350571/1000000)⟩, ⟨167, true, (97693/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨89, true, (162737/500000)⟩, ⟨136, true, (27513/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 35, 36, 38, 39, 41, 46, 48, 49, 50, 51, 53, 56, 62, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [91, 78, 90, 7, 54], ⟨13, true, (108037/1000000)⟩⟩, ⟨.polynomial 68, [82, 39, 31, 71, 18], ⟨127, true, (14501/100000)⟩⟩, ⟨.polynomial 10, [80, 69, 14, 75, 51], ⟨149, true, (122537/1000000)⟩⟩, ⟨.polynomial 69, [81, 41, 45, 73, 20], ⟨137, true, (68183/500000)⟩⟩, ⟨.polynomial 70, [8, 12, 79, 41, 37], ⟨469, true, (177431/1000000)⟩⟩, ⟨.polynomial 71, [20, 6, 79, 26, 19, 93, 64], ⟨479, true, (30509/250000)⟩⟩, ⟨.polynomial 72, [17, 7, 16, 94, 80, 25, 65], ⟨789, true, (59141/500000)⟩⟩, ⟨.polynomial 12, [85, 92, 16, 13, 84, 38, 54], ⟨46, true, (9929/62500)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (9929/62500)⟩, ⟨789, true, (59141/500000)⟩, ⟨479, true, (30509/250000)⟩, ⟨469, true, (177431/1000000)⟩, ⟨137, true, (68183/500000)⟩, ⟨149, true, (122537/1000000)⟩, ⟨127, true, (14501/100000)⟩, ⟨13, true, (108037/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [75, 97, 5, 96, 79, 95, 47], ⟨79, true, (93771/1000000)⟩⟩, ⟨.polynomial 13, [84, 33, 27, 14, 31, 89, 62], ⟨36, true, (28903/250000)⟩⟩, ⟨.polynomial 14, [30, 13, 95, 92, 29, 90, 73], ⟨568, true, (30169/250000)⟩⟩, ⟨.polynomial 16, [96, 27, 52, 91, 29, 14, 74], ⟨689, true, (147189/1000000)⟩⟩, ⟨.polynomial 17, [20, 17, 87, 93, 24, 92, 65], ⟨136, true, (149039/1000000)⟩⟩, ⟨.polynomial 74, [22, 97, 26, 93, 90, 43, 63], ⟨268, true, (48533/500000)⟩⟩, ⟨.polynomial 19, [84, 24, 79, 28, 23, 88, 60], ⟨478, true, (34981/250000)⟩⟩, ⟨.polynomial 23, [20, 53, 96, 91, 22, 51, 65], ⟨267, true, (101831/1000000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (101831/1000000)⟩, ⟨478, true, (34981/250000)⟩, ⟨268, true, (48533/500000)⟩, ⟨136, true, (149039/1000000)⟩, ⟨689, true, (147189/1000000)⟩, ⟨568, true, (30169/250000)⟩, ⟨36, true, (28903/250000)⟩, ⟨79, true, (93771/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [97, 101, 106, 2, 107, 85, 79], ⟨168, true, (72661/500000)⟩⟩, ⟨.polynomial 26, [40, 82, 107, 28, 16, 2, 67], ⟨78, true, (77553/500000)⟩⟩, ⟨.polynomial 28, [47, 10, 98], ⟨24, true, (388047/1000000)⟩⟩, ⟨.polynomial 75, [48, 104, 5], ⟨28, true, (326249/1000000)⟩⟩, ⟨.polynomial 29, [10, 105, 52], ⟨38, true, (331453/1000000)⟩⟩, ⟨.polynomial 76, [48, 12, 95], ⟨39, true, (89787/250000)⟩⟩, ⟨.polynomial 30, [111, 13, 16], ⟨49, true, (308807/1000000)⟩⟩, ⟨.polynomial 31, [111, 5, 49], ⟨58, true, (189121/500000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (189121/500000)⟩, ⟨49, true, (308807/1000000)⟩, ⟨39, true, (89787/250000)⟩, ⟨38, true, (331453/1000000)⟩, ⟨28, true, (326249/1000000)⟩, ⟨24, true, (388047/1000000)⟩, ⟨78, true, (77553/500000)⟩, ⟨168, true, (72661/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 77, [49, 15, 88], ⟨69, true, (309069/1000000)⟩⟩, ⟨.polynomial 32, [7, 16, 18], ⟨89, true, (367159/1000000)⟩⟩, ⟨.polynomial 33, [76, 22, 96], ⟨347, false, (647129/1000000)⟩⟩, ⟨.polynomial 34, [31, 103, 63], ⟨347, true, (170409/500000)⟩⟩, ⟨.polynomial 35, [32, 103, 23], ⟨349, true, (193653/500000)⟩⟩, ⟨.polynomial 38, [99, 14, 94], ⟨148, true, (81481/250000)⟩⟩, ⟨.polynomial 78, [38, 82], ⟨269, true, (27361/200000)⟩⟩, ⟨.polynomial 41, [3, 82], ⟨357, true, (44939/250000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (44939/250000)⟩, ⟨269, true, (27361/200000)⟩, ⟨148, true, (81481/250000)⟩, ⟨349, true, (193653/500000)⟩, ⟨347, true, (170409/500000)⟩, ⟨347, false, (647129/1000000)⟩, ⟨89, true, (367159/1000000)⟩, ⟨69, true, (309069/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 79, [40, 49], ⟨149, true, (132091/1000000)⟩⟩, ⟨.polynomial 43, [38], ⟨123, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [97, 114, 26, 63, 96, 91], ⟨56, false, (593051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [98, 115, 27, 64, 14, 118, 112], ⟨368, true, (125139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [97, 22, 121, 65, 126, 117, 6], ⟨146, true, (357499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [98, 23, 122, 66, 124, 35, 102], ⟨167, true, (317/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [97, 6, 126, 65, 96, 86], ⟨378, false, (489733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [97, 3, 124, 29, 60, 118, 111], ⟨456, true, (7317/50000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (7317/50000)⟩, ⟨378, false, (489733/1000000)⟩, ⟨167, true, (317/3125)⟩, ⟨146, true, (357499/1000000)⟩, ⟨368, true, (125139/1000000)⟩, ⟨56, false, (593051/1000000)⟩, ⟨123, true, (21621/200000)⟩, ⟨149, true, (132091/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨456, true, (7317/50000)⟩, ⟨378, false, (489733/1000000)⟩, ⟨167, true, (317/3125)⟩, ⟨146, true, (357499/1000000)⟩, ⟨368, true, (125139/1000000)⟩, ⟨56, false, (593051/1000000)⟩, ⟨123, true, (21621/200000)⟩, ⟨149, true, (132091/1000000)⟩, ⟨357, true, (44939/250000)⟩, ⟨269, true, (27361/200000)⟩, ⟨148, true, (81481/250000)⟩, ⟨349, true, (193653/500000)⟩, ⟨347, true, (170409/500000)⟩, ⟨347, false, (647129/1000000)⟩, ⟨89, true, (367159/1000000)⟩, ⟨69, true, (309069/1000000)⟩, ⟨58, true, (189121/500000)⟩, ⟨49, true, (308807/1000000)⟩, ⟨39, true, (89787/250000)⟩, ⟨38, true, (331453/1000000)⟩, ⟨28, true, (326249/1000000)⟩, ⟨24, true, (388047/1000000)⟩, ⟨78, true, (77553/500000)⟩, ⟨168, true, (72661/500000)⟩, ⟨267, true, (101831/1000000)⟩, ⟨478, true, (34981/250000)⟩, ⟨136, true, (149039/1000000)⟩, ⟨689, true, (147189/1000000)⟩, ⟨568, true, (30169/250000)⟩, ⟨36, true, (28903/250000)⟩, ⟨79, true, (93771/1000000)⟩, ⟨46, true, (9929/62500)⟩, ⟨789, true, (59141/500000)⟩, ⟨137, true, (68183/500000)⟩, ⟨127, true, (14501/100000)⟩, ⟨13, true, (108037/1000000)⟩, ⟨589, true, (24869/200000)⟩, ⟨489, true, (131047/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨169, true, (312799/1000000)⟩, ⟨378, true, (3151/10000)⟩, ⟨146, false, (590999/1000000)⟩, ⟨45, true, (38903/125000)⟩, ⟨67, true, (61149/500000)⟩, ⟨27, true, (36301/250000)⟩, ⟨126, true, (12031/62500)⟩, ⟨69, false, (314531/500000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 38, 39, 40, 42, 45, 48, 51, 57, 61, 65, 68, 70, 74, 75, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 4, 91, 29, 95, 12, 25], ⟨467, true, (143379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [66, 5, 92, 30, 18, 12, 38], ⟨469, true, (212577/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [65, 79, 95, 97, 93, 78, 25], ⟨678, true, (49731/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 76, 46, 97, 95, 77, 42], ⟨179, true, (31867/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [50, 75, 34, 47, 46, 4, 82], ⟨457, true, (133213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [51, 76, 35, 48, 21, 33, 41], ⟨578, true, (159467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [67, 9, 51, 92, 73, 68, 98], ⟨69, false, (627071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [68, 10, 52, 93, 45, 91], ⟨346, true, (117729/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (117729/1000000)⟩, ⟨69, false, (627071/1000000)⟩, ⟨578, true, (159467/1000000)⟩, ⟨457, true, (133213/1000000)⟩, ⟨179, true, (31867/250000)⟩, ⟨678, true, (49731/500000)⟩, ⟨469, true, (212577/1000000)⟩, ⟨467, true, (143379/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [69, 11, 53, 94, 67, 59], ⟨169, false, (1542/3125)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [56, 8, 33, 95, 106, 105, 102], ⟨16, true, (3907/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [57, 9, 34, 96, 99, 93, 50], ⟨368, true, (127923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [24, 10, 93, 3, 17, 98, 45], ⟨126, true, (99509/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 87, 45, 20, 95, 91, 22], ⟨478, true, (140769/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 10, 2, 95, 111, 57, 33], ⟨26, true, (15093/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [55, 16, 13, 91, 98, 40], ⟨137, true, (35643/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [67, 87, 2, 92, 36, 112, 35], ⟨27, true, (19781/125000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (19781/125000)⟩, ⟨137, true, (35643/250000)⟩, ⟨26, true, (15093/100000)⟩, ⟨478, true, (140769/1000000)⟩, ⟨126, true, (99509/500000)⟩, ⟨368, true, (127923/1000000)⟩, ⟨16, true, (3907/31250)⟩, ⟨169, false, (1542/3125)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 87, 12, 18, 26, 92, 53], ⟨478, true, (144721/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [67, 49, 13, 89, 52, 36, 35], ⟨37, true, (36631/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [68, 50, 14, 90, 8, 109, 33], ⟨67, true, (127611/1000000)⟩⟩, ⟨.polynomial 45, [5, 50, 105], ⟨24, true, (201397/500000)⟩⟩, ⟨.polynomial 46, [49, 51, 12], ⟨34, true, (78441/200000)⟩⟩, ⟨.polynomial 48, [3, 51, 101], ⟨39, true, (184963/500000)⟩⟩, ⟨.polynomial 49, [117, 116, 17], ⟨45, true, (319213/1000000)⟩⟩, ⟨.polynomial 50, [117, 4, 96], ⟨56, true, (313611/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (313611/1000000)⟩, ⟨45, true, (319213/1000000)⟩, ⟨39, true, (184963/500000)⟩, ⟨34, true, (78441/200000)⟩, ⟨24, true, (201397/500000)⟩, ⟨67, true, (127611/1000000)⟩, ⟨37, true, (36631/200000)⟩, ⟨478, true, (144721/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨56, true, (313611/1000000)⟩, ⟨45, true, (319213/1000000)⟩, ⟨39, true, (184963/500000)⟩, ⟨34, true, (78441/200000)⟩, ⟨24, true, (201397/500000)⟩, ⟨67, true, (127611/1000000)⟩, ⟨37, true, (36631/200000)⟩, ⟨478, true, (144721/1000000)⟩, ⟨27, true, (19781/125000)⟩, ⟨137, true, (35643/250000)⟩, ⟨26, true, (15093/100000)⟩, ⟨126, true, (99509/500000)⟩, ⟨368, true, (127923/1000000)⟩, ⟨16, true, (3907/31250)⟩, ⟨346, true, (117729/1000000)⟩, ⟨69, false, (627071/1000000)⟩, ⟨578, true, (159467/1000000)⟩, ⟨179, true, (31867/250000)⟩, ⟨678, true, (49731/500000)⟩, ⟨469, true, (212577/1000000)⟩, ⟨467, true, (143379/1000000)⟩, ⟨167, true, (317/3125)⟩, ⟨146, true, (357499/1000000)⟩, ⟨149, true, (132091/1000000)⟩, ⟨269, true, (27361/200000)⟩, ⟨89, true, (367159/1000000)⟩, ⟨78, true, (77553/500000)⟩, ⟨168, true, (72661/500000)⟩, ⟨136, true, (149039/1000000)⟩, ⟨689, true, (147189/1000000)⟩, ⟨36, true, (28903/250000)⟩, ⟨79, true, (93771/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 26, 27, 31, 33, 38, 46, 47, 50, 51, 53, 54, 62, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [77, 26, 16], ⟨58, true, (407573/1000000)⟩⟩, ⟨.polynomial 52, [6, 32, 55], ⟨69, true, (157191/500000)⟩⟩, ⟨.polynomial 53, [47, 71, 13], ⟨146, false, (584477/1000000)⟩⟩, ⟨.polynomial 54, [72, 27, 22], ⟨249, true, (221191/500000)⟩⟩, ⟨.polynomial 55, [18, 69, 24], ⟨347, true, (88527/250000)⟩⟩, ⟨.polynomial 56, [19, 69, 24], ⟨349, true, (211653/500000)⟩⟩, ⟨.polynomial 57, [34, 18, 33], ⟨138, true, (105571/250000)⟩⟩, ⟨.polynomial 58, [16, 70, 24], ⟨139, true, (2269/6250)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (2269/6250)⟩, ⟨138, true, (105571/250000)⟩, ⟨349, true, (211653/500000)⟩, ⟨347, true, (88527/250000)⟩, ⟨249, true, (221191/500000)⟩, ⟨146, false, (584477/1000000)⟩, ⟨69, true, (157191/500000)⟩, ⟨58, true, (407573/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [73, 20, 26], ⟨378, true, (64077/200000)⟩⟩, ⟨.polynomial 60, [21, 73, 38], ⟨389, true, (23007/62500)⟩⟩, ⟨.polynomial 61, [70, 17, 65], ⟨148, true, (330721/1000000)⟩⟩, ⟨.polynomial 62, [69, 27, 66], ⟨158, true, (345467/1000000)⟩⟩, ⟨.polynomial 63, [33, 29, 66], ⟨169, true, (80477/250000)⟩⟩, ⟨.polynomial 3, [94, 83, 93, 45, 66], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 5, [0, 80, 86, 81, 53], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 6, [0, 37, 84, 82, 60], ⟨346, true, (117731/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (117731/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨169, true, (80477/250000)⟩, ⟨158, true, (345467/1000000)⟩, ⟨148, true, (330721/1000000)⟩, ⟨389, true, (23007/62500)⟩, ⟨378, true, (64077/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [1, 5, 86, 82, 57], ⟨248, true, (28607/250000)⟩⟩, ⟨.polynomial 65, [79, 40, 78, 6, 51], ⟨489, true, (70329/500000)⟩⟩, ⟨.polynomial 66, [19, 75, 53, 79, 52], ⟨59, true, (31569/250000)⟩⟩, ⟨.polynomial 67, [81, 76, 80, 7, 53], ⟨589, true, (133259/1000000)⟩⟩, ⟨.polynomial 8, [100, 87, 99, 6, 65], ⟨13, true, (108049/1000000)⟩⟩, ⟨.polynomial 68, [91, 42, 32, 81, 18], ⟨127, true, (30423/200000)⟩⟩, ⟨.polynomial 69, [89, 43, 50, 82, 19], ⟨137, true, (144163/1000000)⟩⟩, ⟨.polynomial 71, [18, 4, 86, 24, 17, 100, 72], ⟨479, true, (649/5000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (649/5000)⟩, ⟨137, true, (144163/1000000)⟩, ⟨127, true, (30423/200000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨589, true, (133259/1000000)⟩, ⟨59, true, (31569/250000)⟩, ⟨489, true, (70329/500000)⟩, ⟨248, true, (28607/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [15, 5, 14, 101, 87, 23, 73], ⟨789, true, (128461/1000000)⟩⟩, ⟨.polynomial 12, [92, 99, 14, 55, 91, 38, 64], ⟨46, true, (165803/1000000)⟩⟩, ⟨.polynomial 73, [83, 104, 49, 103, 87, 102, 60], ⟨79, true, (48337/500000)⟩⟩, ⟨.polynomial 13, [91, 31, 25, 12, 29, 96, 71], ⟨36, true, (60383/500000)⟩⟩, ⟨.polynomial 14, [28, 11, 102, 99, 27, 97, 81], ⟨568, true, (128597/1000000)⟩⟩, ⟨.polynomial 16, [103, 25, 54, 98, 27, 12, 82], ⟨689, true, (5039/31250)⟩⟩, ⟨.polynomial 17, [17, 15, 94, 100, 22, 99, 74], ⟨136, true, (75931/500000)⟩⟩, ⟨.polynomial 74, [20, 104, 24, 100, 97, 42, 72], ⟨268, true, (101013/1000000)⟩⟩]
def state24 : List Endpoint := [⟨268, true, (101013/1000000)⟩, ⟨136, true, (75931/500000)⟩, ⟨689, true, (5039/31250)⟩, ⟨568, true, (128597/1000000)⟩, ⟨36, true, (60383/500000)⟩, ⟨79, true, (48337/500000)⟩, ⟨46, true, (165803/1000000)⟩, ⟨789, true, (128461/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [92, 22, 87, 26, 21, 95, 70], ⟨478, true, (37811/250000)⟩⟩, ⟨.polynomial 23, [18, 54, 103, 98, 19, 53, 74], ⟨267, true, (103833/1000000)⟩⟩, ⟨.polynomial 24, [104, 108, 113, 2, 114, 93, 87], ⟨168, true, (73459/500000)⟩⟩, ⟨.polynomial 26, [38, 90, 114, 26, 14, 2, 76], ⟨78, true, (81121/500000)⟩⟩, ⟨.polynomial 28, [46, 10, 105], ⟨24, true, (409733/1000000)⟩⟩, ⟨.polynomial 75, [47, 111, 5], ⟨28, true, (344943/1000000)⟩⟩, ⟨.polynomial 29, [10, 112, 50], ⟨38, true, (341689/1000000)⟩⟩, ⟨.polynomial 76, [45, 12, 102], ⟨39, true, (372829/1000000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (372829/1000000)⟩, ⟨38, true, (341689/1000000)⟩, ⟨28, true, (344943/1000000)⟩, ⟨24, true, (409733/1000000)⟩, ⟨78, true, (81121/500000)⟩, ⟨168, true, (73459/500000)⟩, ⟨267, true, (103833/1000000)⟩, ⟨478, true, (37811/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨39, true, (372829/1000000)⟩, ⟨38, true, (341689/1000000)⟩, ⟨28, true, (344943/1000000)⟩, ⟨24, true, (409733/1000000)⟩, ⟨78, true, (81121/500000)⟩, ⟨168, true, (73459/500000)⟩, ⟨267, true, (103833/1000000)⟩, ⟨478, true, (37811/250000)⟩, ⟨268, true, (101013/1000000)⟩, ⟨136, true, (75931/500000)⟩, ⟨689, true, (5039/31250)⟩, ⟨568, true, (128597/1000000)⟩, ⟨36, true, (60383/500000)⟩, ⟨79, true, (48337/500000)⟩, ⟨46, true, (165803/1000000)⟩, ⟨789, true, (128461/1000000)⟩, ⟨479, true, (649/5000)⟩, ⟨137, true, (144163/1000000)⟩, ⟨127, true, (30423/200000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨589, true, (133259/1000000)⟩, ⟨489, true, (70329/500000)⟩, ⟨346, true, (117731/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨169, true, (80477/250000)⟩, ⟨378, true, (64077/200000)⟩, ⟨146, false, (584477/1000000)⟩, ⟨45, true, (319213/1000000)⟩, ⟨67, true, (127611/1000000)⟩, ⟨37, true, (36631/200000)⟩, ⟨27, true, (19781/125000)⟩, ⟨26, true, (15093/100000)⟩, ⟨126, true, (99509/500000)⟩, ⟨368, true, (127923/1000000)⟩, ⟨69, false, (627071/1000000)⟩, ⟨578, true, (159467/1000000)⟩, ⟨469, true, (212577/1000000)⟩, ⟨467, true, (143379/1000000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 31, 37, 41, 45, 46, 48, 50, 51, 52, 55, 56, 59, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [83, 13, 16], ⟨49, true, (159737/500000)⟩⟩, ⟨.polynomial 31, [83, 5, 36], ⟨58, true, (414709/1000000)⟩⟩, ⟨.polynomial 77, [30, 15, 61], ⟨69, true, (63457/200000)⟩⟩, ⟨.polynomial 32, [7, 16, 18], ⟨89, true, (387377/1000000)⟩⟩, ⟨.polynomial 80, [78, 10, 41], ⟨247, true, (85053/250000)⟩⟩, ⟨.polynomial 33, [51, 22, 70], ⟨347, false, (159833/250000)⟩⟩, ⟨.polynomial 34, [28, 76, 43], ⟨347, true, (35411/100000)⟩⟩, ⟨.polynomial 35, [29, 76, 43], ⟨349, true, (105827/250000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (105827/250000)⟩, ⟨347, true, (35411/100000)⟩, ⟨347, false, (159833/250000)⟩, ⟨247, true, (85053/250000)⟩, ⟨89, true, (387377/1000000)⟩, ⟨69, true, (63457/200000)⟩, ⟨58, true, (414709/1000000)⟩, ⟨49, true, (159737/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 38, [73, 15, 68], ⟨148, true, (84311/250000)⟩⟩, ⟨.polynomial 78, [33, 57], ⟨269, true, (140789/1000000)⟩⟩, ⟨.polynomial 41, [3, 57], ⟨357, true, (186767/1000000)⟩⟩, ⟨.polynomial 79, [35, 37], ⟨149, true, (13799/100000)⟩⟩, ⟨.polynomial 43, [35], ⟨123, true, (10811/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 87, 27, 44, 70, 65], ⟨56, false, (592623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 22, 93, 45, 98, 89, 5], ⟨146, true, (45211/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 23, 94, 46, 98, 10, 22], ⟨467, true, (74229/500000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (74229/500000)⟩, ⟨146, true, (45211/125000)⟩, ⟨56, false, (592623/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨149, true, (13799/100000)⟩, ⟨357, true, (186767/1000000)⟩, ⟨269, true, (140789/1000000)⟩, ⟨148, true, (84311/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 24, 95, 47, 97, 34, 76], ⟨167, true, (102593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [71, 6, 99, 46, 70, 62], ⟨378, false, (488767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [71, 51, 97, 30, 45, 91, 85], ⟨456, true, (18653/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [72, 52, 98, 31, 18, 11, 40], ⟨469, true, (113823/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [71, 36, 33, 103, 99, 84, 30], ⟨678, true, (10067/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 82, 49, 103, 101, 83, 45], ⟨179, true, (64461/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 81, 35, 50, 49, 3, 88], ⟨457, true, (135217/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [57, 82, 36, 51, 21, 34, 43], ⟨578, true, (85989/500000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (85989/500000)⟩, ⟨457, true, (135217/1000000)⟩, ⟨179, true, (64461/500000)⟩, ⟨678, true, (10067/100000)⟩, ⟨469, true, (113823/500000)⟩, ⟨456, true, (18653/125000)⟩, ⟨378, false, (488767/1000000)⟩, ⟨167, true, (102593/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [74, 9, 56, 98, 79, 75, 104], ⟨69, false, (625867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 10, 57, 99, 48, 97], ⟨346, true, (14781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [64, 10, 32, 100, 111, 110, 107], ⟨16, true, (125653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [65, 11, 33, 101, 104, 98, 52], ⟨368, true, (64377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [74, 13, 37, 2, 75, 67], ⟨456, false, (375743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [23, 13, 99, 3, 16, 104, 47], ⟨126, true, (8059/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 9, 2, 100, 116, 60, 32], ⟨26, true, (79063/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [57, 14, 15, 96, 103, 40], ⟨137, true, (145981/1000000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (145981/1000000)⟩, ⟨26, true, (79063/500000)⟩, ⟨126, true, (8059/40000)⟩, ⟨456, false, (375743/1000000)⟩, ⟨368, true, (64377/500000)⟩, ⟨16, true, (125653/1000000)⟩, ⟨346, true, (14781/125000)⟩, ⟨69, false, (625867/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨137, true, (145981/1000000)⟩, ⟨26, true, (79063/500000)⟩, ⟨126, true, (8059/40000)⟩, ⟨456, false, (375743/1000000)⟩, ⟨368, true, (64377/500000)⟩, ⟨16, true, (125653/1000000)⟩, ⟨346, true, (14781/125000)⟩, ⟨69, false, (625867/1000000)⟩, ⟨578, true, (85989/500000)⟩, ⟨457, true, (135217/1000000)⟩, ⟨179, true, (64461/500000)⟩, ⟨678, true, (10067/100000)⟩, ⟨469, true, (113823/500000)⟩, ⟨167, true, (102593/1000000)⟩, ⟨467, true, (74229/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨149, true, (13799/100000)⟩, ⟨269, true, (140789/1000000)⟩, ⟨148, true, (84311/250000)⟩, ⟨89, true, (387377/1000000)⟩, ⟨69, true, (63457/200000)⟩, ⟨39, true, (372829/1000000)⟩, ⟨38, true, (341689/1000000)⟩, ⟨28, true, (344943/1000000)⟩, ⟨24, true, (409733/1000000)⟩, ⟨78, true, (81121/500000)⟩, ⟨168, true, (73459/500000)⟩, ⟨478, true, (37811/250000)⟩, ⟨268, true, (101013/1000000)⟩, ⟨136, true, (75931/500000)⟩, ⟨689, true, (5039/31250)⟩, ⟨36, true, (60383/500000)⟩, ⟨79, true, (48337/500000)⟩, ⟨46, true, (165803/1000000)⟩, ⟨789, true, (128461/1000000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 22, 23, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 45, 46, 47, 51, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [41, 58, 27, 63, 24, 83, 23], ⟨27, true, (32647/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [41, 35, 11, 59, 36, 23, 22], ⟨37, true, (18739/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [42, 36, 12, 60, 7, 79, 22], ⟨67, true, (32327/250000)⟩⟩, ⟨.polynomial 45, [4, 36, 75], ⟨24, true, (416929/1000000)⟩⟩, ⟨.polynomial 81, [5, 81, 32], ⟨28, true, (352139/1000000)⟩⟩, ⟨.polynomial 46, [36, 38, 11], ⟨34, true, (404817/1000000)⟩⟩, ⟨.polynomial 47, [57, 83, 10], ⟨36, false, (343393/1000000)⟩⟩, ⟨.polynomial 48, [5, 39, 73], ⟨39, true, (47133/125000)⟩⟩]
def state30 : List Endpoint := [⟨39, true, (47133/125000)⟩, ⟨36, false, (343393/1000000)⟩, ⟨34, true, (404817/1000000)⟩, ⟨28, true, (352139/1000000)⟩, ⟨24, true, (416929/1000000)⟩, ⟨67, true, (32327/250000)⟩, ⟨37, true, (18739/100000)⟩, ⟨27, true, (32647/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [89, 88, 17], ⟨45, true, (321217/1000000)⟩⟩, ⟨.polynomial 50, [89, 6, 68], ⟨56, true, (78827/250000)⟩⟩, ⟨.polynomial 51, [90, 35, 18], ⟨58, true, (21361/50000)⟩⟩, ⟨.polynomial 52, [8, 43, 68], ⟨69, true, (159491/500000)⟩⟩, ⟨.polynomial 53, [60, 84, 14], ⟨146, false, (29101/50000)⟩⟩, ⟨.polynomial 54, [85, 30, 25], ⟨249, true, (92287/200000)⟩⟩, ⟨.polynomial 55, [20, 82, 28], ⟨347, true, (179853/500000)⟩⟩, ⟨.polynomial 56, [21, 82, 27], ⟨349, true, (219447/500000)⟩⟩]
def state31 : List Endpoint := [⟨349, true, (219447/500000)⟩, ⟨347, true, (179853/500000)⟩, ⟨249, true, (92287/200000)⟩, ⟨146, false, (29101/50000)⟩, ⟨69, true, (159491/500000)⟩, ⟨58, true, (21361/50000)⟩, ⟨56, true, (78827/250000)⟩, ⟨45, true, (321217/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [45, 20, 42], ⟨138, true, (213767/500000)⟩⟩, ⟨.polynomial 58, [17, 83, 27], ⟨139, true, (367903/1000000)⟩⟩, ⟨.polynomial 59, [86, 22, 29], ⟨378, true, (40303/125000)⟩⟩, ⟨.polynomial 60, [23, 86, 49], ⟨389, true, (191501/500000)⟩⟩, ⟨.polynomial 62, [81, 28, 78], ⟨158, true, (178989/500000)⟩⟩, ⟨.polynomial 63, [34, 31, 78], ⟨169, true, (64903/200000)⟩⟩, ⟨.polynomial 82, [106, 89, 14, 98, 15], ⟨239, true, (25461/200000)⟩⟩, ⟨.polynomial 7, [59, 41, 96, 92, 68], ⟨248, true, (115233/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (115233/1000000)⟩, ⟨239, true, (25461/200000)⟩, ⟨169, true, (64903/200000)⟩, ⟨158, true, (178989/500000)⟩, ⟨389, true, (191501/500000)⟩, ⟨378, true, (40303/125000)⟩, ⟨139, true, (367903/1000000)⟩, ⟨138, true, (213767/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [89, 40, 88, 42, 62], ⟨489, true, (144433/1000000)⟩⟩, ⟨.polynomial 66, [16, 85, 64, 89, 63], ⟨59, true, (25377/200000)⟩⟩, ⟨.polynomial 67, [91, 86, 90, 5, 64], ⟨589, true, (137061/1000000)⟩⟩, ⟨.polynomial 68, [100, 40, 29, 90, 14], ⟨127, true, (6181/40000)⟩⟩, ⟨.polynomial 69, [98, 41, 57, 91, 15], ⟨137, true, (146597/1000000)⟩⟩, ⟨.polynomial 71, [14, 3, 95, 20, 13, 109, 81], ⟨479, true, (132723/1000000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 110, 96, 19, 82], ⟨789, true, (132643/1000000)⟩⟩, ⟨.polynomial 12, [101, 108, 49, 62, 100, 36, 74], ⟨46, true, (339/2000)⟩⟩]
def state33 : List Endpoint := [⟨46, true, (339/2000)⟩, ⟨789, true, (132643/1000000)⟩, ⟨479, true, (132723/1000000)⟩, ⟨137, true, (146597/1000000)⟩, ⟨127, true, (6181/40000)⟩, ⟨589, true, (137061/1000000)⟩, ⟨59, true, (25377/200000)⟩, ⟨489, true, (144433/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [92, 113, 48, 112, 96, 111, 70], ⟨79, true, (98467/1000000)⟩⟩, ⟨.polynomial 83, [109, 52, 100, 28, 10, 110, 84], ⟨269, true, (142643/1000000)⟩⟩, ⟨.polynomial 13, [101, 30, 22, 70, 26, 106, 81], ⟨36, true, (12359/100000)⟩⟩, ⟨.polynomial 14, [25, 11, 112, 109, 24, 107, 91], ⟨568, true, (26379/200000)⟩⟩, ⟨.polynomial 16, [113, 22, 55, 108, 24, 12, 92], ⟨689, true, (41919/250000)⟩⟩, ⟨.polynomial 17, [15, 73, 104, 110, 19, 109, 84], ⟨136, true, (152699/1000000)⟩⟩, ⟨.polynomial 74, [56, 114, 21, 110, 107, 40, 83], ⟨268, true, (102523/1000000)⟩⟩, ⟨.polynomial 19, [102, 19, 97, 23, 57, 105, 81], ⟨478, true, (156231/1000000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (156231/1000000)⟩, ⟨268, true, (102523/1000000)⟩, ⟨136, true, (152699/1000000)⟩, ⟨689, true, (41919/250000)⟩, ⟨568, true, (26379/200000)⟩, ⟨36, true, (12359/100000)⟩, ⟨269, true, (142643/1000000)⟩, ⟨79, true, (98467/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨478, true, (156231/1000000)⟩, ⟨268, true, (102523/1000000)⟩, ⟨136, true, (152699/1000000)⟩, ⟨689, true, (41919/250000)⟩, ⟨568, true, (26379/200000)⟩, ⟨36, true, (12359/100000)⟩, ⟨269, true, (142643/1000000)⟩, ⟨79, true, (98467/1000000)⟩, ⟨46, true, (339/2000)⟩, ⟨789, true, (132643/1000000)⟩, ⟨479, true, (132723/1000000)⟩, ⟨137, true, (146597/1000000)⟩, ⟨127, true, (6181/40000)⟩, ⟨589, true, (137061/1000000)⟩, ⟨489, true, (144433/1000000)⟩, ⟨169, true, (64903/200000)⟩, ⟨378, true, (40303/125000)⟩, ⟨349, true, (219447/500000)⟩, ⟨347, true, (179853/500000)⟩, ⟨146, false, (29101/50000)⟩, ⟨45, true, (321217/1000000)⟩, ⟨34, true, (404817/1000000)⟩, ⟨67, true, (32327/250000)⟩, ⟨37, true, (18739/100000)⟩, ⟨27, true, (32647/200000)⟩, ⟨26, true, (79063/500000)⟩, ⟨126, true, (8059/40000)⟩, ⟨456, false, (375743/1000000)⟩, ⟨368, true, (64377/500000)⟩, ⟨69, false, (625867/1000000)⟩, ⟨578, true, (85989/500000)⟩, ⟨167, true, (102593/1000000)⟩, ⟨467, true, (74229/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 21, 24, 25, 27, 31, 34, 37, 38, 39, 41, 42, 43, 44, 47, 48, 53, 54, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 23, [35, 31, 71, 66, 33, 32, 44], ⟨267, true, (52301/500000)⟩⟩, ⟨.polynomial 24, [72, 76, 81, 2, 82, 61, 56], ⟨168, true, (18441/125000)⟩⟩, ⟨.polynomial 26, [23, 59, 82, 18, 36, 2, 46], ⟨78, true, (41211/250000)⟩⟩, ⟨.polynomial 28, [28, 11, 73], ⟨24, true, (210313/500000)⟩⟩, ⟨.polynomial 75, [29, 79, 5], ⟨28, true, (353649/1000000)⟩⟩, ⟨.polynomial 29, [10, 80, 33], ⟨38, true, (5396/15625)⟩⟩, ⟨.polynomial 76, [29, 13, 70], ⟨39, true, (378857/1000000)⟩⟩, ⟨.polynomial 30, [86, 14, 17], ⟨49, true, (32419/100000)⟩⟩]
def state35 : List Endpoint := [⟨49, true, (32419/100000)⟩, ⟨39, true, (378857/1000000)⟩, ⟨38, true, (5396/15625)⟩, ⟨28, true, (353649/1000000)⟩, ⟨24, true, (210313/500000)⟩, ⟨78, true, (41211/250000)⟩, ⟨168, true, (18441/125000)⟩, ⟨267, true, (52301/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [86, 5, 38], ⟨58, true, (214911/500000)⟩⟩, ⟨.polynomial 77, [31, 16, 65], ⟨69, true, (12831/40000)⟩⟩, ⟨.polynomial 32, [7, 17, 19], ⟨89, true, (197977/500000)⟩⟩, ⟨.polynomial 80, [81, 10, 43], ⟨247, true, (17303/50000)⟩⟩, ⟨.polynomial 33, [56, 23, 73], ⟨347, false, (318449/500000)⟩⟩, ⟨.polynomial 38, [74, 13, 70], ⟨148, true, (342231/1000000)⟩⟩, ⟨.polynomial 41, [32, 59], ⟨357, true, (94859/500000)⟩⟩, ⟨.polynomial 79, [30, 34], ⟨149, true, (139887/1000000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (139887/1000000)⟩, ⟨357, true, (94859/500000)⟩, ⟨148, true, (342231/1000000)⟩, ⟨347, false, (318449/500000)⟩, ⟨247, true, (17303/50000)⟩, ⟨89, true, (197977/500000)⟩, ⟨69, true, (12831/40000)⟩, ⟨58, true, (214911/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 84, [48, 43], ⟨567, true, (9393/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [72, 87, 25, 42, 71, 66], ⟨56, false, (296207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 19, 93, 43, 98, 89, 4], ⟨146, true, (72759/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 20, 94, 44, 98, 7, 19], ⟨467, true, (30303/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 21, 95, 45, 97, 32, 77], ⟨167, true, (12873/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 6, 99, 44, 71, 64], ⟨378, false, (488387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [72, 50, 97, 27, 42, 91, 85], ⟨456, true, (150013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 51, 98, 28, 15, 40, 37], ⟨469, true, (116921/500000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (116921/500000)⟩, ⟨456, true, (150013/1000000)⟩, ⟨378, false, (488387/1000000)⟩, ⟨167, true, (12873/125000)⟩, ⟨467, true, (30303/200000)⟩, ⟨146, true, (72759/200000)⟩, ⟨56, false, (296207/500000)⟩, ⟨567, true, (9393/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [72, 34, 31, 103, 99, 84, 27], ⟨678, true, (6337/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 47, 103, 101, 83, 40], ⟨179, true, (2021/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 82, 33, 48, 46, 3, 88], ⟨457, true, (135881/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [56, 83, 34, 49, 18, 31, 40], ⟨578, true, (11077/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [75, 9, 54, 98, 80, 76, 104], ⟨69, false, (625261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [76, 10, 55, 99, 64, 97], ⟨346, true, (29627/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [66, 10, 29, 100, 111, 110, 107], ⟨16, true, (25179/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [67, 11, 30, 101, 104, 98, 47], ⟨368, true, (5163/40000)⟩⟩]
def state38 : List Endpoint := [⟨368, true, (5163/40000)⟩, ⟨16, true, (25179/200000)⟩, ⟨346, true, (29627/250000)⟩, ⟨69, false, (625261/1000000)⟩, ⟨578, true, (11077/62500)⟩, ⟨457, true, (135881/1000000)⟩, ⟨179, true, (2021/15625)⟩, ⟨678, true, (6337/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [76, 13, 34, 2, 77, 69], ⟨456, false, (93807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 13, 99, 3, 66, 104, 45], ⟨126, true, (101149/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 9, 2, 100, 116, 58, 29], ⟨26, true, (32239/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [54, 14, 15, 96, 103, 37], ⟨137, true, (147197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [76, 93, 36, 97, 32, 117, 31], ⟨27, true, (20707/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [76, 46, 11, 94, 71, 31, 30], ⟨37, true, (189031/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [77, 47, 12, 95, 7, 113, 28], ⟨67, true, (130023/1000000)⟩⟩, ⟨.polynomial 45, [4, 47, 109], ⟨24, true, (84739/200000)⟩⟩]
def state39 : List Endpoint := [⟨24, true, (84739/200000)⟩, ⟨67, true, (130023/1000000)⟩, ⟨37, true, (189031/1000000)⟩, ⟨27, true, (20707/125000)⟩, ⟨137, true, (147197/1000000)⟩, ⟨26, true, (32239/200000)⟩, ⟨126, true, (101149/500000)⟩, ⟨456, false, (93807/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨24, true, (84739/200000)⟩, ⟨67, true, (130023/1000000)⟩, ⟨37, true, (189031/1000000)⟩, ⟨27, true, (20707/125000)⟩, ⟨137, true, (147197/1000000)⟩, ⟨26, true, (32239/200000)⟩, ⟨126, true, (101149/500000)⟩, ⟨456, false, (93807/250000)⟩, ⟨368, true, (5163/40000)⟩, ⟨16, true, (25179/200000)⟩, ⟨346, true, (29627/250000)⟩, ⟨69, false, (625261/1000000)⟩, ⟨578, true, (11077/62500)⟩, ⟨457, true, (135881/1000000)⟩, ⟨179, true, (2021/15625)⟩, ⟨678, true, (6337/62500)⟩, ⟨469, true, (116921/500000)⟩, ⟨167, true, (12873/125000)⟩, ⟨467, true, (30303/200000)⟩, ⟨567, true, (9393/100000)⟩, ⟨149, true, (139887/1000000)⟩, ⟨148, true, (342231/1000000)⟩, ⟨89, true, (197977/500000)⟩, ⟨78, true, (41211/250000)⟩, ⟨168, true, (18441/125000)⟩, ⟨268, true, (102523/1000000)⟩, ⟨136, true, (152699/1000000)⟩, ⟨689, true, (41919/250000)⟩, ⟨36, true, (12359/100000)⟩, ⟨269, true, (142643/1000000)⟩, ⟨79, true, (98467/1000000)⟩, ⟨46, true, (339/2000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 26, 29, 37, 38, 41, 42, 43, 45, 46, 47, 48, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 81, [5, 74, 25], ⟨28, true, (178359/500000)⟩⟩, ⟨.polynomial 46, [29, 32, 11], ⟨34, true, (205799/500000)⟩⟩, ⟨.polynomial 47, [51, 76, 10], ⟨36, false, (10721/31250)⟩⟩, ⟨.polynomial 48, [5, 33, 66], ⟨39, true, (190249/500000)⟩⟩, ⟨.polynomial 49, [82, 81, 17], ⟨45, true, (321881/1000000)⟩⟩, ⟨.polynomial 50, [82, 6, 24], ⟨56, true, (316953/1000000)⟩⟩, ⟨.polynomial 51, [83, 29, 18], ⟨58, true, (108769/250000)⟩⟩, ⟨.polynomial 52, [8, 37, 62], ⟨69, true, (32149/100000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (32149/100000)⟩, ⟨58, true, (108769/250000)⟩, ⟨56, true, (316953/1000000)⟩, ⟨45, true, (321881/1000000)⟩, ⟨39, true, (190249/500000)⟩, ⟨36, false, (10721/31250)⟩, ⟨34, true, (205799/500000)⟩, ⟨28, true, (178359/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [54, 77, 14], ⟨146, false, (581197/1000000)⟩⟩, ⟨.polynomial 54, [78, 38, 25], ⟨249, true, (93897/200000)⟩⟩, ⟨.polynomial 55, [20, 75, 28], ⟨347, true, (363023/1000000)⟩⟩, ⟨.polynomial 56, [21, 75, 27], ⟨349, true, (8907/20000)⟩⟩, ⟨.polynomial 57, [38, 20, 36], ⟨138, true, (214651/500000)⟩⟩, ⟨.polynomial 58, [17, 76, 27], ⟨139, true, (369541/1000000)⟩⟩, ⟨.polynomial 59, [79, 22, 29], ⟨378, true, (323467/1000000)⟩⟩, ⟨.polynomial 60, [23, 79, 42], ⟨389, true, (389751/1000000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (389751/1000000)⟩, ⟨378, true, (323467/1000000)⟩, ⟨139, true, (369541/1000000)⟩, ⟨138, true, (214651/500000)⟩, ⟨349, true, (8907/20000)⟩, ⟨347, true, (363023/1000000)⟩, ⟨249, true, (93897/200000)⟩, ⟨146, false, (581197/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 62, [74, 28, 72], ⟨158, true, (11351/31250)⟩⟩, ⟨.polynomial 63, [34, 31, 72], ⟨169, true, (20333/62500)⟩⟩, ⟨.polynomial 82, [99, 82, 14, 91, 15], ⟨239, true, (25671/200000)⟩⟩, ⟨.polynomial 7, [53, 40, 89, 85, 62], ⟨248, true, (14481/125000)⟩⟩, ⟨.polynomial 65, [82, 40, 81, 41, 56], ⟨489, true, (73263/500000)⟩⟩, ⟨.polynomial 66, [16, 78, 58, 82, 57], ⟨59, true, (63543/500000)⟩⟩, ⟨.polynomial 67, [84, 79, 83, 5, 58], ⟨589, true, (69329/500000)⟩⟩, ⟨.polynomial 68, [93, 40, 29, 83, 14], ⟨127, true, (77671/500000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (77671/500000)⟩, ⟨589, true, (69329/500000)⟩, ⟨59, true, (63543/500000)⟩, ⟨489, true, (73263/500000)⟩, ⟨248, true, (14481/125000)⟩, ⟨239, true, (25671/200000)⟩, ⟨169, true, (20333/62500)⟩, ⟨158, true, (11351/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [91, 41, 50, 84, 15], ⟨137, true, (29481/200000)⟩⟩, ⟨.polynomial 71, [14, 3, 88, 20, 13, 102, 75], ⟨479, true, (67021/500000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 103, 89, 19, 76], ⟨789, true, (67209/500000)⟩⟩, ⟨.polynomial 12, [94, 101, 48, 55, 93, 36, 68], ⟨46, true, (85903/500000)⟩⟩, ⟨.polynomial 73, [85, 106, 48, 105, 89, 104, 64], ⟨79, true, (24761/250000)⟩⟩, ⟨.polynomial 83, [102, 51, 93, 28, 10, 103, 78], ⟨269, true, (144981/1000000)⟩⟩, ⟨.polynomial 13, [94, 30, 22, 64, 26, 99, 75], ⟨36, true, (62491/500000)⟩⟩, ⟨.polynomial 14, [25, 11, 105, 102, 24, 100, 85], ⟨568, true, (133511/1000000)⟩⟩]
def state43 : List Endpoint := [⟨568, true, (133511/1000000)⟩, ⟨36, true, (62491/500000)⟩, ⟨269, true, (144981/1000000)⟩, ⟨79, true, (24761/250000)⟩, ⟨46, true, (85903/500000)⟩, ⟨789, true, (67209/500000)⟩, ⟨479, true, (67021/500000)⟩, ⟨137, true, (29481/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [106, 22, 54, 101, 24, 12, 86], ⟨689, true, (85311/500000)⟩⟩, ⟨.polynomial 17, [15, 67, 97, 103, 19, 102, 78], ⟨136, true, (152973/1000000)⟩⟩, ⟨.polynomial 74, [55, 107, 21, 103, 100, 40, 77], ⟨268, true, (103327/1000000)⟩⟩, ⟨.polynomial 19, [95, 19, 91, 23, 56, 98, 75], ⟨478, true, (158683/1000000)⟩⟩, ⟨.polynomial 23, [70, 53, 106, 101, 68, 54, 79], ⟨267, true, (105027/1000000)⟩⟩, ⟨.polynomial 24, [107, 111, 116, 2, 117, 96, 91], ⟨168, true, (147853/1000000)⟩⟩, ⟨.polynomial 26, [36, 94, 117, 23, 71, 2, 81], ⟨78, true, (166197/1000000)⟩⟩, ⟨.polynomial 28, [44, 11, 108], ⟨24, true, (426001/1000000)⟩⟩]
def state44 : List Endpoint := [⟨24, true, (426001/1000000)⟩, ⟨78, true, (166197/1000000)⟩, ⟨168, true, (147853/1000000)⟩, ⟨267, true, (105027/1000000)⟩, ⟨478, true, (158683/1000000)⟩, ⟨268, true, (103327/1000000)⟩, ⟨136, true, (152973/1000000)⟩, ⟨689, true, (85311/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨24, true, (426001/1000000)⟩, ⟨78, true, (166197/1000000)⟩, ⟨168, true, (147853/1000000)⟩, ⟨267, true, (105027/1000000)⟩, ⟨478, true, (158683/1000000)⟩, ⟨268, true, (103327/1000000)⟩, ⟨136, true, (152973/1000000)⟩, ⟨689, true, (85311/500000)⟩, ⟨568, true, (133511/1000000)⟩, ⟨36, true, (62491/500000)⟩, ⟨269, true, (144981/1000000)⟩, ⟨79, true, (24761/250000)⟩, ⟨46, true, (85903/500000)⟩, ⟨789, true, (67209/500000)⟩, ⟨479, true, (67021/500000)⟩, ⟨137, true, (29481/200000)⟩, ⟨127, true, (77671/500000)⟩, ⟨589, true, (69329/500000)⟩, ⟨489, true, (73263/500000)⟩, ⟨169, true, (20333/62500)⟩, ⟨378, true, (323467/1000000)⟩, ⟨349, true, (8907/20000)⟩, ⟨347, true, (363023/1000000)⟩, ⟨146, false, (581197/1000000)⟩, ⟨45, true, (321881/1000000)⟩, ⟨67, true, (130023/1000000)⟩, ⟨37, true, (189031/1000000)⟩, ⟨27, true, (20707/125000)⟩, ⟨26, true, (32239/200000)⟩, ⟨126, true, (101149/500000)⟩, ⟨456, false, (93807/250000)⟩, ⟨368, true, (5163/40000)⟩, ⟨69, false, (625261/1000000)⟩, ⟨578, true, (11077/62500)⟩, ⟨467, true, (30303/200000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 28, 29, 31, 35, 41, 42, 43, 45, 46, 47, 48, 51, 52, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [28, 77, 5], ⟨28, true, (178761/500000)⟩⟩, ⟨.polynomial 29, [10, 78, 32], ⟨38, true, (347057/1000000)⟩⟩, ⟨.polynomial 76, [28, 13, 68], ⟨39, true, (15243/40000)⟩⟩, ⟨.polynomial 30, [84, 14, 17], ⟨49, true, (163043/500000)⟩⟩, ⟨.polynomial 31, [84, 5, 37], ⟨58, true, (436429/1000000)⟩⟩, ⟨.polynomial 77, [30, 16, 63], ⟨69, true, (322067/1000000)⟩⟩, ⟨.polynomial 32, [7, 17, 19], ⟨89, true, (399659/1000000)⟩⟩, ⟨.polynomial 80, [79, 10, 41], ⟨247, true, (174771/500000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (174771/500000)⟩, ⟨89, true, (399659/1000000)⟩, ⟨69, true, (322067/1000000)⟩, ⟨58, true, (436429/1000000)⟩, ⟨49, true, (163043/500000)⟩, ⟨39, true, (15243/40000)⟩, ⟨38, true, (347057/1000000)⟩, ⟨28, true, (178761/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [54, 23, 71], ⟨347, false, (63609/100000)⟩⟩, ⟨.polynomial 38, [72, 13, 68], ⟨148, true, (344683/1000000)⟩⟩, ⟨.polynomial 41, [32, 57], ⟨357, true, (191467/1000000)⟩⟩, ⟨.polynomial 79, [30, 34], ⟨149, true, (140499/1000000)⟩⟩, ⟨.polynomial 84, [46, 42], ⟨567, true, (4797/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [70, 85, 25, 41, 69, 64], ⟨56, false, (23693/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 19, 91, 42, 96, 87, 4], ⟨146, true, (364823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 20, 92, 43, 96, 7, 19], ⟨467, true, (38277/250000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (38277/250000)⟩, ⟨146, true, (364823/1000000)⟩, ⟨56, false, (23693/40000)⟩, ⟨567, true, (4797/50000)⟩, ⟨149, true, (140499/1000000)⟩, ⟨357, true, (191467/1000000)⟩, ⟨148, true, (344683/1000000)⟩, ⟨347, false, (63609/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 21, 93, 44, 95, 32, 75], ⟨167, true, (103117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [70, 6, 97, 43, 69, 62], ⟨378, false, (6103/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [70, 49, 95, 27, 42, 89, 83], ⟨456, true, (75147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [71, 50, 96, 28, 15, 40, 37], ⟨469, true, (23671/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [70, 34, 31, 101, 97, 82, 27], ⟨678, true, (101723/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 46, 101, 99, 81, 40], ⟨179, true, (129477/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 80, 33, 47, 46, 3, 86], ⟨457, true, (68059/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [55, 81, 34, 48, 18, 31, 40], ⟨578, true, (44909/250000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (44909/250000)⟩, ⟨457, true, (68059/500000)⟩, ⟨179, true, (129477/1000000)⟩, ⟨678, true, (101723/1000000)⟩, ⟨469, true, (23671/100000)⟩, ⟨456, true, (75147/500000)⟩, ⟨378, false, (6103/12500)⟩, ⟨167, true, (103117/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [73, 9, 53, 96, 78, 74, 102], ⟨69, false, (312483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [74, 10, 54, 97, 62, 95], ⟨346, true, (23727/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [64, 10, 29, 98, 109, 108, 105], ⟨16, true, (126029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [65, 11, 30, 99, 102, 96, 47], ⟨368, true, (129239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [74, 13, 34, 2, 75, 67], ⟨456, false, (93763/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 13, 97, 3, 64, 102, 45], ⟨126, true, (202579/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 9, 2, 98, 114, 57, 29], ⟨26, true, (81309/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [54, 14, 15, 94, 101, 37], ⟨137, true, (18451/125000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (18451/125000)⟩, ⟨26, true, (81309/500000)⟩, ⟨126, true, (202579/1000000)⟩, ⟨456, false, (93763/250000)⟩, ⟨368, true, (129239/1000000)⟩, ⟨16, true, (126029/1000000)⟩, ⟨346, true, (23727/200000)⟩, ⟨69, false, (312483/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨137, true, (18451/125000)⟩, ⟨26, true, (81309/500000)⟩, ⟨126, true, (202579/1000000)⟩, ⟨456, false, (93763/250000)⟩, ⟨368, true, (129239/1000000)⟩, ⟨16, true, (126029/1000000)⟩, ⟨346, true, (23727/200000)⟩, ⟨69, false, (312483/500000)⟩, ⟨578, true, (44909/250000)⟩, ⟨457, true, (68059/500000)⟩, ⟨179, true, (129477/1000000)⟩, ⟨678, true, (101723/1000000)⟩, ⟨469, true, (23671/100000)⟩, ⟨167, true, (103117/1000000)⟩, ⟨467, true, (38277/250000)⟩, ⟨567, true, (4797/50000)⟩, ⟨149, true, (140499/1000000)⟩, ⟨148, true, (344683/1000000)⟩, ⟨89, true, (399659/1000000)⟩, ⟨69, true, (322067/1000000)⟩, ⟨39, true, (15243/40000)⟩, ⟨38, true, (347057/1000000)⟩, ⟨28, true, (178761/500000)⟩, ⟨24, true, (426001/1000000)⟩, ⟨78, true, (166197/1000000)⟩, ⟨168, true, (147853/1000000)⟩, ⟨478, true, (158683/1000000)⟩, ⟨268, true, (103327/1000000)⟩, ⟨136, true, (152973/1000000)⟩, ⟨689, true, (85311/500000)⟩, ⟨36, true, (62491/500000)⟩, ⟨269, true, (144981/1000000)⟩, ⟨79, true, (24761/250000)⟩, ⟨46, true, (85903/500000)⟩, ⟨789, true, (67209/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 22, 25, 26, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [42, 59, 26, 63, 23, 83, 22], ⟨27, true, (83399/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [42, 35, 11, 60, 37, 22, 21], ⟨37, true, (189697/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [43, 36, 12, 61, 7, 79, 21], ⟨67, true, (32577/250000)⟩⟩, ⟨.polynomial 45, [4, 36, 75], ⟨24, true, (13357/31250)⟩⟩, ⟨.polynomial 81, [5, 81, 31], ⟨28, true, (71789/200000)⟩⟩, ⟨.polynomial 46, [35, 38, 11], ⟨34, true, (415423/1000000)⟩⟩, ⟨.polynomial 47, [58, 83, 10], ⟨36, false, (85727/250000)⟩⟩, ⟨.polynomial 48, [5, 39, 73], ⟨39, true, (381741/1000000)⟩⟩]
def state49 : List Endpoint := [⟨39, true, (381741/1000000)⟩, ⟨36, false, (85727/250000)⟩, ⟨34, true, (415423/1000000)⟩, ⟨28, true, (71789/200000)⟩, ⟨24, true, (13357/31250)⟩, ⟨67, true, (32577/250000)⟩, ⟨37, true, (189697/1000000)⟩, ⟨27, true, (83399/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [89, 88, 17], ⟨45, true, (161059/500000)⟩⟩, ⟨.polynomial 50, [89, 6, 24], ⟨56, true, (19953/62500)⟩⟩, ⟨.polynomial 51, [90, 34, 18], ⟨58, true, (438833/1000000)⟩⟩, ⟨.polynomial 52, [8, 43, 69], ⟨69, true, (20147/62500)⟩⟩, ⟨.polynomial 53, [61, 84, 14], ⟨146, false, (145229/250000)⟩⟩, ⟨.polynomial 54, [85, 44, 25], ⟨249, true, (474691/1000000)⟩⟩, ⟨.polynomial 55, [20, 82, 28], ⟨347, true, (364743/1000000)⟩⟩, ⟨.polynomial 56, [21, 82, 27], ⟨349, true, (89669/200000)⟩⟩]
def state50 : List Endpoint := [⟨349, true, (89669/200000)⟩, ⟨347, true, (364743/1000000)⟩, ⟨249, true, (474691/1000000)⟩, ⟨146, false, (145229/250000)⟩, ⟨69, true, (20147/62500)⟩, ⟨58, true, (438833/1000000)⟩, ⟨56, true, (19953/62500)⟩, ⟨45, true, (161059/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [44, 20, 41], ⟨138, true, (86013/200000)⟩⟩, ⟨.polynomial 58, [17, 83, 27], ⟨139, true, (74017/200000)⟩⟩, ⟨.polynomial 59, [86, 22, 29], ⟨378, true, (161981/500000)⟩⟩, ⟨.polynomial 60, [23, 86, 48], ⟨389, true, (392861/1000000)⟩⟩, ⟨.polynomial 62, [81, 28, 79], ⟨158, true, (91409/250000)⟩⟩, ⟨.polynomial 63, [34, 31, 79], ⟨169, true, (162797/500000)⟩⟩, ⟨.polynomial 82, [106, 89, 14, 98, 15], ⟨239, true, (64377/500000)⟩⟩, ⟨.polynomial 7, [60, 40, 96, 92, 69], ⟨248, true, (116151/1000000)⟩⟩]
def state51 : List Endpoint := [⟨248, true, (116151/1000000)⟩, ⟨239, true, (64377/500000)⟩, ⟨169, true, (162797/500000)⟩, ⟨158, true, (91409/250000)⟩, ⟨389, true, (392861/1000000)⟩, ⟨378, true, (161981/500000)⟩, ⟨139, true, (74017/200000)⟩, ⟨138, true, (86013/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 65, [89, 40, 88, 41, 63], ⟨489, true, (147457/1000000)⟩⟩, ⟨.polynomial 66, [16, 85, 65, 89, 64], ⟨59, true, (63579/500000)⟩⟩, ⟨.polynomial 67, [91, 86, 90, 5, 65], ⟨589, true, (139389/1000000)⟩⟩, ⟨.polynomial 68, [100, 40, 29, 90, 14], ⟨127, true, (155621/1000000)⟩⟩, ⟨.polynomial 69, [98, 41, 56, 91, 15], ⟨137, true, (923/6250)⟩⟩, ⟨.polynomial 71, [14, 3, 95, 20, 13, 109, 82], ⟨479, true, (16833/125000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 110, 96, 19, 83], ⟨789, true, (27049/200000)⟩⟩, ⟨.polynomial 12, [101, 108, 48, 61, 100, 36, 75], ⟨46, true, (172959/1000000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (172959/1000000)⟩, ⟨789, true, (27049/200000)⟩, ⟨479, true, (16833/125000)⟩, ⟨137, true, (923/6250)⟩, ⟨127, true, (155621/1000000)⟩, ⟨589, true, (139389/1000000)⟩, ⟨59, true, (63579/500000)⟩, ⟨489, true, (147457/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 73, [92, 113, 48, 112, 96, 111, 71], ⟨79, true, (9923/100000)⟩⟩, ⟨.polynomial 83, [109, 51, 100, 28, 10, 110, 85], ⟨269, true, (73011/500000)⟩⟩, ⟨.polynomial 13, [101, 30, 22, 71, 26, 106, 82], ⟨36, true, (7851/62500)⟩⟩, ⟨.polynomial 14, [25, 11, 112, 109, 24, 107, 92], ⟨568, true, (134543/1000000)⟩⟩, ⟨.polynomial 16, [113, 22, 54, 108, 24, 12, 93], ⟨689, true, (17211/100000)⟩⟩, ⟨.polynomial 17, [15, 74, 104, 110, 19, 109, 85], ⟨136, true, (19133/125000)⟩⟩, ⟨.polynomial 74, [55, 114, 21, 110, 107, 40, 84], ⟨268, true, (51849/500000)⟩⟩, ⟨.polynomial 19, [102, 19, 98, 23, 56, 105, 82], ⟨478, true, (159837/1000000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (159837/1000000)⟩, ⟨268, true, (51849/500000)⟩, ⟨136, true, (19133/125000)⟩, ⟨689, true, (17211/100000)⟩, ⟨568, true, (134543/1000000)⟩, ⟨36, true, (7851/62500)⟩, ⟨269, true, (73011/500000)⟩, ⟨79, true, (9923/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨478, true, (159837/1000000)⟩, ⟨268, true, (51849/500000)⟩, ⟨136, true, (19133/125000)⟩, ⟨689, true, (17211/100000)⟩, ⟨568, true, (134543/1000000)⟩, ⟨36, true, (7851/62500)⟩, ⟨269, true, (73011/500000)⟩, ⟨79, true, (9923/100000)⟩, ⟨46, true, (172959/1000000)⟩, ⟨789, true, (27049/200000)⟩, ⟨479, true, (16833/125000)⟩, ⟨137, true, (923/6250)⟩, ⟨127, true, (155621/1000000)⟩, ⟨589, true, (139389/1000000)⟩, ⟨489, true, (147457/1000000)⟩, ⟨169, true, (162797/500000)⟩, ⟨378, true, (161981/500000)⟩, ⟨349, true, (89669/200000)⟩, ⟨347, true, (364743/1000000)⟩, ⟨146, false, (145229/250000)⟩, ⟨45, true, (161059/500000)⟩, ⟨34, true, (415423/1000000)⟩, ⟨67, true, (32577/250000)⟩, ⟨37, true, (189697/1000000)⟩, ⟨27, true, (83399/500000)⟩, ⟨26, true, (81309/500000)⟩, ⟨126, true, (202579/1000000)⟩, ⟨456, false, (93763/250000)⟩, ⟨368, true, (129239/1000000)⟩, ⟨69, false, (312483/500000)⟩, ⟨578, true, (44909/250000)⟩, ⟨167, true, (103117/1000000)⟩, ⟨467, true, (38277/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 21, 24, 25, 27, 31, 34, 37, 38, 39, 41, 42, 43, 44, 47, 48, 53, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 23, [35, 31, 71, 66, 33, 32, 44], ⟨267, true, (2631/25000)⟩⟩, ⟨.polynomial 24, [72, 76, 81, 2, 82, 61, 56], ⟨168, true, (148003/1000000)⟩⟩, ⟨.polynomial 26, [23, 59, 82, 18, 36, 2, 46], ⟨78, true, (166903/1000000)⟩⟩, ⟨.polynomial 28, [28, 11, 73], ⟨24, true, (428577/1000000)⟩⟩, ⟨.polynomial 75, [29, 79, 5], ⟨28, true, (89829/250000)⟩⟩, ⟨.polynomial 29, [10, 80, 33], ⟨38, true, (69571/200000)⟩⟩, ⟨.polynomial 76, [29, 13, 70], ⟨39, true, (381927/1000000)⟩⟩, ⟨.polynomial 30, [86, 14, 17], ⟨49, true, (163447/500000)⟩⟩]
def state54 : List Endpoint := [⟨49, true, (163447/500000)⟩, ⟨39, true, (381927/1000000)⟩, ⟨38, true, (69571/200000)⟩, ⟨28, true, (89829/250000)⟩, ⟨24, true, (428577/1000000)⟩, ⟨78, true, (166903/1000000)⟩, ⟨168, true, (148003/1000000)⟩, ⟨267, true, (2631/25000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 31, [86, 5, 38], ⟨58, true, (439539/1000000)⟩⟩, ⟨.polynomial 77, [31, 16, 65], ⟨69, true, (161269/500000)⟩⟩, ⟨.polynomial 32, [7, 17, 19], ⟨89, true, (200689/500000)⟩⟩, ⟨.polynomial 80, [81, 10, 43], ⟨247, true, (87837/250000)⟩⟩, ⟨.polynomial 33, [56, 23, 73], ⟨347, false, (127163/200000)⟩⟩, ⟨.polynomial 38, [74, 13, 70], ⟨148, true, (345837/1000000)⟩⟩, ⟨.polynomial 41, [32, 59], ⟨357, true, (1539/8000)⟩⟩, ⟨.polynomial 79, [30, 34], ⟨149, true, (140703/1000000)⟩⟩]
def state55 : List Endpoint := [⟨149, true, (140703/1000000)⟩, ⟨357, true, (1539/8000)⟩, ⟨148, true, (345837/1000000)⟩, ⟨347, false, (127163/200000)⟩, ⟨247, true, (87837/250000)⟩, ⟨89, true, (200689/500000)⟩, ⟨69, true, (161269/500000)⟩, ⟨58, true, (439539/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 84, [48, 43], ⟨567, true, (3879/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [72, 87, 25, 42, 71, 66], ⟨56, false, (148071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 19, 93, 43, 98, 89, 4], ⟨146, true, (182657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 20, 94, 44, 98, 7, 19], ⟨467, true, (38473/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 21, 95, 45, 97, 32, 77], ⟨167, true, (51581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 6, 99, 44, 71, 64], ⟨378, false, (24409/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [72, 50, 97, 27, 42, 91, 85], ⟨456, true, (30083/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 51, 98, 28, 15, 40, 37], ⟨469, true, (59501/250000)⟩⟩]
def state56 : List Endpoint := [⟨469, true, (59501/250000)⟩, ⟨456, true, (30083/200000)⟩, ⟨378, false, (24409/50000)⟩, ⟨167, true, (51581/500000)⟩, ⟨467, true, (38473/250000)⟩, ⟨146, true, (182657/500000)⟩, ⟨56, false, (148071/250000)⟩, ⟨567, true, (3879/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [72, 34, 31, 103, 99, 84, 27], ⟨678, true, (101891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 47, 103, 101, 83, 40], ⟨179, true, (129521/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 82, 33, 48, 46, 3, 88], ⟨457, true, (13621/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [56, 83, 34, 49, 18, 31, 40], ⟨578, true, (180939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [75, 9, 54, 98, 80, 76, 104], ⟨69, false, (24993/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [76, 10, 55, 99, 64, 97], ⟨346, true, (23739/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [66, 10, 29, 100, 111, 110, 107], ⟨16, true, (7881/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [67, 11, 30, 101, 104, 98, 47], ⟨368, true, (32329/250000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (32329/250000)⟩, ⟨16, true, (7881/62500)⟩, ⟨346, true, (23739/200000)⟩, ⟨69, false, (24993/40000)⟩, ⟨578, true, (180939/1000000)⟩, ⟨457, true, (13621/100000)⟩, ⟨179, true, (129521/1000000)⟩, ⟨678, true, (101891/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [76, 13, 34, 2, 77, 69], ⟨456, false, (374989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 13, 99, 3, 66, 104, 45], ⟨126, true, (50669/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 9, 2, 100, 116, 58, 29], ⟨26, true, (81641/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [54, 14, 15, 96, 103, 37], ⟨137, true, (36937/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [76, 93, 36, 97, 32, 117, 31], ⟨27, true, (83669/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [76, 46, 11, 94, 71, 31, 30], ⟨37, true, (189977/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [77, 47, 12, 95, 7, 113, 28], ⟨67, true, (16303/125000)⟩⟩, ⟨.polynomial 45, [4, 47, 109], ⟨24, true, (429241/1000000)⟩⟩]
def state58 : List Endpoint := [⟨24, true, (429241/1000000)⟩, ⟨67, true, (16303/125000)⟩, ⟨37, true, (189977/1000000)⟩, ⟨27, true, (83669/500000)⟩, ⟨137, true, (36937/250000)⟩, ⟨26, true, (81641/500000)⟩, ⟨126, true, (50669/250000)⟩, ⟨456, false, (374989/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨24, true, (429241/1000000)⟩, ⟨67, true, (16303/125000)⟩, ⟨37, true, (189977/1000000)⟩, ⟨27, true, (83669/500000)⟩, ⟨137, true, (36937/250000)⟩, ⟨26, true, (81641/500000)⟩, ⟨126, true, (50669/250000)⟩, ⟨456, false, (374989/1000000)⟩, ⟨368, true, (32329/250000)⟩, ⟨16, true, (7881/62500)⟩, ⟨346, true, (23739/200000)⟩, ⟨69, false, (24993/40000)⟩, ⟨578, true, (180939/1000000)⟩, ⟨457, true, (13621/100000)⟩, ⟨179, true, (129521/1000000)⟩, ⟨678, true, (101891/1000000)⟩, ⟨469, true, (59501/250000)⟩, ⟨167, true, (51581/500000)⟩, ⟨467, true, (38473/250000)⟩, ⟨567, true, (3879/40000)⟩, ⟨149, true, (140703/1000000)⟩, ⟨148, true, (345837/1000000)⟩, ⟨89, true, (200689/500000)⟩, ⟨78, true, (166903/1000000)⟩, ⟨168, true, (148003/1000000)⟩, ⟨268, true, (51849/500000)⟩, ⟨136, true, (19133/125000)⟩, ⟨689, true, (17211/100000)⟩, ⟨36, true, (7851/62500)⟩, ⟨269, true, (73011/500000)⟩, ⟨79, true, (9923/100000)⟩, ⟨46, true, (172959/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 26, 29, 37, 38, 41, 42, 43, 45, 46, 47, 48, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 81, [5, 74, 25], ⟨28, true, (17999/50000)⟩⟩, ⟨.polynomial 46, [29, 32, 11], ⟨34, true, (41727/100000)⟩⟩, ⟨.polynomial 47, [51, 76, 10], ⟨36, false, (342831/1000000)⟩⟩, ⟨.polynomial 48, [5, 33, 66], ⟨39, true, (382207/1000000)⟩⟩, ⟨.polynomial 49, [82, 81, 17], ⟨45, true, (32221/100000)⟩⟩, ⟨.polynomial 50, [82, 6, 24], ⟨56, true, (320399/1000000)⟩⟩, ⟨.polynomial 51, [83, 29, 18], ⟨58, true, (220421/500000)⟩⟩, ⟨.polynomial 52, [8, 37, 62], ⟨69, true, (161327/500000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (161327/500000)⟩, ⟨58, true, (220421/500000)⟩, ⟨56, true, (320399/1000000)⟩, ⟨45, true, (32221/100000)⟩, ⟨39, true, (382207/1000000)⟩, ⟨36, false, (342831/1000000)⟩, ⟨34, true, (41727/100000)⟩, ⟨28, true, (17999/50000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 53, [54, 77, 14], ⟨146, false, (580819/1000000)⟩⟩, ⟨.polynomial 54, [78, 38, 25], ⟨249, true, (238513/500000)⟩⟩, ⟨.polynomial 55, [20, 75, 28], ⟨347, true, (365587/1000000)⟩⟩, ⟨.polynomial 56, [21, 75, 27], ⟨349, true, (449699/1000000)⟩⟩, ⟨.polynomial 57, [38, 20, 36], ⟨138, true, (430383/1000000)⟩⟩, ⟨.polynomial 58, [17, 76, 27], ⟨139, true, (370269/1000000)⟩⟩, ⟨.polynomial 59, [79, 22, 29], ⟨378, true, (324207/1000000)⟩⟩, ⟨.polynomial 60, [23, 79, 42], ⟨389, true, (197213/500000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (197213/500000)⟩, ⟨378, true, (324207/1000000)⟩, ⟨139, true, (370269/1000000)⟩, ⟨138, true, (430383/1000000)⟩, ⟨349, true, (449699/1000000)⟩, ⟨347, true, (365587/1000000)⟩, ⟨249, true, (238513/500000)⟩, ⟨146, false, (580819/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 62, [74, 28, 72], ⟨158, true, (366939/1000000)⟩⟩, ⟨.polynomial 63, [34, 31, 72], ⟨169, true, (325683/1000000)⟩⟩, ⟨.polynomial 82, [99, 82, 14, 91, 15], ⟨239, true, (128909/1000000)⟩⟩, ⟨.polynomial 7, [53, 40, 89, 85, 62], ⟨248, true, (116293/1000000)⟩⟩, ⟨.polynomial 65, [82, 40, 81, 41, 56], ⟨489, true, (14787/100000)⟩⟩, ⟨.polynomial 66, [16, 78, 58, 82, 57], ⟨59, true, (63593/500000)⟩⟩, ⟨.polynomial 67, [84, 79, 83, 5, 58], ⟨589, true, (27957/200000)⟩⟩, ⟨.polynomial 68, [93, 40, 29, 83, 14], ⟨127, true, (38929/250000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (38929/250000)⟩, ⟨589, true, (27957/200000)⟩, ⟨59, true, (63593/500000)⟩, ⟨489, true, (14787/100000)⟩, ⟨248, true, (116293/1000000)⟩, ⟨239, true, (128909/1000000)⟩, ⟨169, true, (325683/1000000)⟩, ⟨158, true, (366939/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 69, [91, 41, 50, 84, 15], ⟨137, true, (147773/1000000)⟩⟩, ⟨.polynomial 71, [14, 3, 88, 20, 13, 102, 75], ⟨479, true, (16869/125000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 103, 89, 19, 76], ⟨789, true, (13567/100000)⟩⟩, ⟨.polynomial 12, [94, 101, 48, 55, 93, 36, 68], ⟨46, true, (34699/200000)⟩⟩, ⟨.polynomial 73, [85, 106, 48, 105, 89, 104, 64], ⟨79, true, (24823/250000)⟩⟩, ⟨.polynomial 83, [102, 51, 93, 28, 10, 103, 78], ⟨269, true, (146501/1000000)⟩⟩, ⟨.polynomial 13, [94, 30, 22, 64, 26, 99, 75], ⟨36, true, (25179/200000)⟩⟩, ⟨.polynomial 14, [25, 11, 105, 102, 24, 100, 85], ⟨568, true, (135073/1000000)⟩⟩]
def state62 : List Endpoint := [⟨568, true, (135073/1000000)⟩, ⟨36, true, (25179/200000)⟩, ⟨269, true, (146501/1000000)⟩, ⟨79, true, (24823/250000)⟩, ⟨46, true, (34699/200000)⟩, ⟨789, true, (13567/100000)⟩, ⟨479, true, (16869/125000)⟩, ⟨137, true, (147773/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 16, [106, 22, 54, 101, 24, 12, 86], ⟨689, true, (172773/1000000)⟩⟩, ⟨.polynomial 17, [15, 67, 97, 103, 19, 102, 78], ⟨136, true, (76547/500000)⟩⟩, ⟨.polynomial 74, [55, 107, 21, 103, 100, 40, 77], ⟨268, true, (20773/200000)⟩⟩, ⟨.polynomial 19, [95, 19, 91, 23, 56, 98, 75], ⟨478, true, (80193/500000)⟩⟩, ⟨.polynomial 23, [70, 53, 106, 101, 68, 54, 79], ⟨267, true, (52671/500000)⟩⟩, ⟨.polynomial 24, [107, 111, 116, 2, 117, 96, 91], ⟨168, true, (148071/1000000)⟩⟩, ⟨.polynomial 26, [36, 94, 117, 23, 71, 2, 81], ⟨78, true, (33449/200000)⟩⟩, ⟨.polynomial 28, [44, 11, 108], ⟨24, true, (429777/1000000)⟩⟩]
def state63 : List Endpoint := [⟨24, true, (429777/1000000)⟩, ⟨78, true, (33449/200000)⟩, ⟨168, true, (148071/1000000)⟩, ⟨267, true, (52671/500000)⟩, ⟨478, true, (80193/500000)⟩, ⟨268, true, (20773/200000)⟩, ⟨136, true, (76547/500000)⟩, ⟨689, true, (172773/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨24, true, (429777/1000000)⟩, ⟨78, true, (33449/200000)⟩, ⟨168, true, (148071/1000000)⟩, ⟨267, true, (52671/500000)⟩, ⟨478, true, (80193/500000)⟩, ⟨268, true, (20773/200000)⟩, ⟨136, true, (76547/500000)⟩, ⟨689, true, (172773/1000000)⟩, ⟨568, true, (135073/1000000)⟩, ⟨36, true, (25179/200000)⟩, ⟨269, true, (146501/1000000)⟩, ⟨79, true, (24823/250000)⟩, ⟨46, true, (34699/200000)⟩, ⟨789, true, (13567/100000)⟩, ⟨479, true, (16869/125000)⟩, ⟨137, true, (147773/1000000)⟩, ⟨127, true, (38929/250000)⟩, ⟨589, true, (27957/200000)⟩, ⟨489, true, (14787/100000)⟩, ⟨169, true, (325683/1000000)⟩, ⟨378, true, (324207/1000000)⟩, ⟨349, true, (449699/1000000)⟩, ⟨347, true, (365587/1000000)⟩, ⟨146, false, (580819/1000000)⟩, ⟨45, true, (32221/100000)⟩, ⟨67, true, (16303/125000)⟩, ⟨37, true, (189977/1000000)⟩, ⟨27, true, (83669/500000)⟩, ⟨26, true, (81641/500000)⟩, ⟨126, true, (50669/250000)⟩, ⟨456, false, (374989/1000000)⟩, ⟨368, true, (32329/250000)⟩, ⟨69, false, (24993/40000)⟩, ⟨578, true, (180939/1000000)⟩, ⟨467, true, (38473/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 28, 29, 31, 35, 41, 42, 43, 45, 46, 47, 48, 51, 52, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 75, [28, 77, 5], ⟨28, true, (360147/1000000)⟩⟩, ⟨.polynomial 29, [10, 78, 32], ⟨38, true, (348211/1000000)⟩⟩, ⟨.polynomial 76, [28, 13, 68], ⟨39, true, (382269/1000000)⟩⟩, ⟨.polynomial 30, [84, 14, 17], ⟨49, true, (81811/250000)⟩⟩, ⟨.polynomial 31, [84, 5, 37], ⟨58, true, (13787/31250)⟩⟩, ⟨.polynomial 77, [30, 16, 63], ⟨69, true, (80679/250000)⟩⟩, ⟨.polynomial 32, [7, 17, 19], ⟨89, true, (402207/1000000)⟩⟩, ⟨.polynomial 80, [79, 10, 41], ⟨247, true, (176117/500000)⟩⟩]
def state64 : List Endpoint := [⟨247, true, (176117/500000)⟩, ⟨89, true, (402207/1000000)⟩, ⟨69, true, (80679/250000)⟩, ⟨58, true, (13787/31250)⟩, ⟨49, true, (81811/250000)⟩, ⟨39, true, (382269/1000000)⟩, ⟨38, true, (348211/1000000)⟩, ⟨28, true, (360147/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 33, [54, 23, 71], ⟨347, false, (317861/500000)⟩⟩, ⟨.polynomial 38, [72, 13, 68], ⟨148, true, (173193/500000)⟩⟩, ⟨.polynomial 41, [32, 57], ⟨357, true, (9641/50000)⟩⟩, ⟨.polynomial 79, [30, 34], ⟨149, true, (140773/1000000)⟩⟩, ⟨.polynomial 84, [46, 42], ⟨567, true, (97481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [70, 85, 25, 41, 69, 64], ⟨56, false, (118453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 19, 91, 42, 96, 87, 4], ⟨146, true, (91387/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 20, 92, 43, 96, 7, 19], ⟨467, true, (154269/1000000)⟩⟩]
def state65 : List Endpoint := [⟨467, true, (154269/1000000)⟩, ⟨146, true, (91387/250000)⟩, ⟨56, false, (118453/200000)⟩, ⟨567, true, (97481/1000000)⟩, ⟨149, true, (140773/1000000)⟩, ⟨357, true, (9641/50000)⟩, ⟨148, true, (173193/500000)⟩, ⟨347, false, (317861/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 21, 93, 44, 95, 32, 75], ⟨167, true, (103177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [70, 6, 97, 43, 69, 62], ⟨378, false, (97631/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [70, 49, 95, 27, 42, 89, 83], ⟨456, true, (150467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [71, 50, 96, 28, 15, 40, 37], ⟨469, true, (119291/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [70, 34, 31, 101, 97, 82, 27], ⟨678, true, (20393/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 46, 101, 99, 81, 40], ⟨179, true, (2024/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 80, 33, 47, 46, 3, 86], ⟨457, true, (17031/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [55, 81, 34, 48, 18, 31, 40], ⟨578, true, (90809/500000)⟩⟩]
def state66 : List Endpoint := [⟨578, true, (90809/500000)⟩, ⟨457, true, (17031/125000)⟩, ⟨179, true, (2024/15625)⟩, ⟨678, true, (20393/200000)⟩, ⟨469, true, (119291/500000)⟩, ⟨456, true, (150467/1000000)⟩, ⟨378, false, (97631/200000)⟩, ⟨167, true, (103177/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [73, 9, 53, 96, 78, 74, 102], ⟨69, false, (312379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [74, 10, 54, 97, 62, 95], ⟨346, true, (29681/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [64, 10, 29, 98, 109, 108, 105], ⟨16, true, (7883/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [65, 11, 30, 99, 102, 96, 47], ⟨368, true, (25871/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [74, 13, 34, 2, 75, 67], ⟨456, false, (374967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 13, 97, 3, 64, 102, 45], ⟨126, true, (20271/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 9, 2, 98, 114, 57, 29], ⟨26, true, (163593/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [54, 14, 15, 94, 101, 37], ⟨137, true, (29559/200000)⟩⟩]
def state67 : List Endpoint := [⟨137, true, (29559/200000)⟩, ⟨26, true, (163593/1000000)⟩, ⟨126, true, (20271/100000)⟩, ⟨456, false, (374967/1000000)⟩, ⟨368, true, (25871/200000)⟩, ⟨16, true, (7883/62500)⟩, ⟨346, true, (29681/250000)⟩, ⟨69, false, (312379/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨137, true, (29559/200000)⟩, ⟨26, true, (163593/1000000)⟩, ⟨126, true, (20271/100000)⟩, ⟨456, false, (374967/1000000)⟩, ⟨368, true, (25871/200000)⟩, ⟨16, true, (7883/62500)⟩, ⟨346, true, (29681/250000)⟩, ⟨69, false, (312379/500000)⟩, ⟨578, true, (90809/500000)⟩, ⟨457, true, (17031/125000)⟩, ⟨179, true, (2024/15625)⟩, ⟨678, true, (20393/200000)⟩, ⟨469, true, (119291/500000)⟩, ⟨167, true, (103177/1000000)⟩, ⟨467, true, (154269/1000000)⟩, ⟨567, true, (97481/1000000)⟩, ⟨149, true, (140773/1000000)⟩, ⟨148, true, (173193/500000)⟩, ⟨89, true, (402207/1000000)⟩, ⟨69, true, (80679/250000)⟩, ⟨39, true, (382269/1000000)⟩, ⟨38, true, (348211/1000000)⟩, ⟨28, true, (360147/1000000)⟩, ⟨24, true, (429777/1000000)⟩, ⟨78, true, (33449/200000)⟩, ⟨168, true, (148071/1000000)⟩, ⟨478, true, (80193/500000)⟩, ⟨268, true, (20773/200000)⟩, ⟨136, true, (76547/500000)⟩, ⟨689, true, (172773/1000000)⟩, ⟨36, true, (25179/200000)⟩, ⟨269, true, (146501/1000000)⟩, ⟨79, true, (24823/250000)⟩, ⟨46, true, (34699/200000)⟩, ⟨789, true, (13567/100000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 22, 25, 26, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [42, 58, 26, 62, 23, 82, 22], ⟨27, true, (167589/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [42, 35, 11, 59, 37, 22, 21], ⟨37, true, (38019/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [43, 36, 12, 60, 7, 78, 21], ⟨67, true, (5219/40000)⟩⟩, ⟨.polynomial 45, [4, 36, 74], ⟨24, true, (53761/125000)⟩⟩, ⟨.polynomial 81, [5, 80, 31], ⟨28, true, (180229/500000)⟩⟩, ⟨.polynomial 46, [35, 38, 11], ⟨34, true, (209057/500000)⟩⟩, ⟨.polynomial 47, [58, 82, 10], ⟨36, false, (42849/125000)⟩⟩, ⟨.polynomial 48, [5, 39, 72], ⟨39, true, (382387/1000000)⟩⟩]
def state68 : List Endpoint := [⟨39, true, (382387/1000000)⟩, ⟨36, false, (42849/125000)⟩, ⟨34, true, (209057/500000)⟩, ⟨28, true, (180229/500000)⟩, ⟨24, true, (53761/125000)⟩, ⟨67, true, (5219/40000)⟩, ⟨37, true, (38019/200000)⟩, ⟨27, true, (167589/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 49, [88, 87, 17], ⟨45, true, (40281/125000)⟩⟩, ⟨.polynomial 50, [88, 6, 24], ⟨56, true, (80239/250000)⟩⟩, ⟨.polynomial 51, [89, 34, 18], ⟨58, true, (441863/1000000)⟩⟩, ⟨.polynomial 52, [8, 43, 68], ⟨69, true, (322767/1000000)⟩⟩, ⟨.polynomial 53, [61, 83, 14], ⟨146, false, (116157/200000)⟩⟩, ⟨.polynomial 54, [84, 44, 25], ⟨249, true, (478083/1000000)⟩⟩, ⟨.polynomial 55, [20, 81, 28], ⟨347, true, (365993/1000000)⟩⟩, ⟨.polynomial 56, [21, 81, 27], ⟨349, true, (225153/500000)⟩⟩]
def state69 : List Endpoint := [⟨349, true, (225153/500000)⟩, ⟨347, true, (365993/1000000)⟩, ⟨249, true, (478083/1000000)⟩, ⟨146, false, (116157/200000)⟩, ⟨69, true, (322767/1000000)⟩, ⟨58, true, (441863/1000000)⟩, ⟨56, true, (80239/250000)⟩, ⟨45, true, (40281/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 57, [44, 20, 41], ⟨138, true, (10763/25000)⟩⟩, ⟨.polynomial 58, [17, 82, 27], ⟨139, true, (370331/1000000)⟩⟩, ⟨.polynomial 59, [85, 22, 29], ⟨378, true, (2027/6250)⟩⟩, ⟨.polynomial 60, [23, 85, 48], ⟨389, true, (49391/125000)⟩⟩, ⟨.polynomial 62, [80, 28, 78], ⟨158, true, (183809/500000)⟩⟩, ⟨.polynomial 63, [34, 31, 78], ⟨169, true, (325713/1000000)⟩⟩, ⟨.polynomial 82, [105, 88, 14, 97, 15], ⟨239, true, (128973/1000000)⟩⟩, ⟨.polynomial 7, [60, 40, 95, 91, 69], ⟨248, true, (116361/1000000)⟩⟩]
def state70 : List Endpoint := [⟨248, true, (116361/1000000)⟩, ⟨239, true, (128973/1000000)⟩, ⟨169, true, (325713/1000000)⟩, ⟨158, true, (183809/500000)⟩, ⟨389, true, (49391/125000)⟩, ⟨378, true, (2027/6250)⟩, ⟨139, true, (370331/1000000)⟩, ⟨138, true, (10763/25000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 65, [88, 40, 87, 41, 63], ⟨489, true, (74029/500000)⟩⟩, ⟨.polynomial 66, [16, 84, 65, 88, 64], ⟨59, true, (63599/500000)⟩⟩, ⟨.polynomial 67, [90, 85, 89, 5, 65], ⟨589, true, (139991/1000000)⟩⟩, ⟨.polynomial 68, [99, 40, 29, 89, 14], ⟨127, true, (155749/1000000)⟩⟩, ⟨.polynomial 69, [97, 41, 56, 90, 15], ⟨137, true, (36951/250000)⟩⟩, ⟨.polynomial 71, [14, 3, 94, 20, 13, 108, 82], ⟨479, true, (33771/250000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 109, 95, 19, 83], ⟨789, true, (67937/500000)⟩⟩, ⟨.polynomial 12, [100, 107, 48, 61, 99, 36, 75], ⟨46, true, (173739/1000000)⟩⟩]
def state71 : List Endpoint := [⟨46, true, (173739/1000000)⟩, ⟨789, true, (67937/500000)⟩, ⟨479, true, (33771/250000)⟩, ⟨137, true, (36951/250000)⟩, ⟨127, true, (155749/1000000)⟩, ⟨589, true, (139991/1000000)⟩, ⟨59, true, (63599/500000)⟩, ⟨489, true, (74029/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 73, [91, 112, 48, 111, 95, 110, 71], ⟨79, true, (99313/1000000)⟩⟩, ⟨.polynomial 83, [108, 51, 99, 28, 10, 109, 85], ⟨269, true, (146727/1000000)⟩⟩, ⟨.polynomial 13, [100, 30, 22, 71, 26, 105, 82], ⟨36, true, (63009/500000)⟩⟩, ⟨.polynomial 14, [25, 11, 111, 108, 24, 106, 91], ⟨568, true, (16917/125000)⟩⟩, ⟨.polynomial 16, [112, 22, 54, 107, 24, 12, 92], ⟨689, true, (86539/500000)⟩⟩, ⟨.polynomial 17, [15, 74, 103, 109, 19, 108, 85], ⟨136, true, (9569/62500)⟩⟩, ⟨.polynomial 74, [55, 113, 21, 109, 106, 40, 84], ⟨268, true, (103941/1000000)⟩⟩, ⟨.polynomial 19, [101, 19, 97, 23, 56, 104, 82], ⟨478, true, (40159/250000)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (40159/250000)⟩, ⟨268, true, (103941/1000000)⟩, ⟨136, true, (9569/62500)⟩, ⟨689, true, (86539/500000)⟩, ⟨568, true, (16917/125000)⟩, ⟨36, true, (63009/500000)⟩, ⟨269, true, (146727/1000000)⟩, ⟨79, true, (99313/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨478, true, (40159/250000)⟩, ⟨268, true, (103941/1000000)⟩, ⟨136, true, (9569/62500)⟩, ⟨689, true, (86539/500000)⟩, ⟨568, true, (16917/125000)⟩, ⟨36, true, (63009/500000)⟩, ⟨269, true, (146727/1000000)⟩, ⟨79, true, (99313/1000000)⟩, ⟨46, true, (173739/1000000)⟩, ⟨789, true, (67937/500000)⟩, ⟨479, true, (33771/250000)⟩, ⟨137, true, (36951/250000)⟩, ⟨127, true, (155749/1000000)⟩, ⟨589, true, (139991/1000000)⟩, ⟨489, true, (74029/500000)⟩, ⟨169, true, (325713/1000000)⟩, ⟨378, true, (2027/6250)⟩, ⟨349, true, (225153/500000)⟩, ⟨347, true, (365993/1000000)⟩, ⟨146, false, (116157/200000)⟩, ⟨45, true, (40281/125000)⟩, ⟨34, true, (209057/500000)⟩, ⟨67, true, (5219/40000)⟩, ⟨37, true, (38019/200000)⟩, ⟨27, true, (167589/1000000)⟩, ⟨26, true, (163593/1000000)⟩, ⟨126, true, (20271/100000)⟩, ⟨456, false, (374967/1000000)⟩, ⟨368, true, (25871/200000)⟩, ⟨69, false, (312379/500000)⟩, ⟨578, true, (90809/500000)⟩, ⟨167, true, (103177/1000000)⟩, ⟨467, true, (154269/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 21, 24, 25, 27, 31, 34, 37, 38, 39, 41, 42, 43, 44, 47, 48, 53, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 23, [35, 31, 69, 64, 33, 32, 44], ⟨267, true, (10539/100000)⟩⟩, ⟨.polynomial 24, [70, 73, 78, 2, 79, 59, 55], ⟨168, true, (74051/500000)⟩⟩, ⟨.polynomial 26, [23, 58, 79, 18, 36, 2, 46], ⟨78, true, (167401/1000000)⟩⟩, ⟨.polynomial 28, [28, 11, 71], ⟨24, true, (107583/250000)⟩⟩, ⟨.polynomial 75, [29, 76, 5], ⟨28, true, (180267/500000)⟩⟩, ⟨.polynomial 29, [10, 77, 33], ⟨38, true, (348373/1000000)⟩⟩, ⟨.polynomial 76, [29, 13, 68], ⟨39, true, (47801/125000)⟩⟩, ⟨.polynomial 30, [83, 14, 17], ⟨49, true, (327397/1000000)⟩⟩]
def state73 : List Endpoint := [⟨49, true, (327397/1000000)⟩, ⟨39, true, (47801/125000)⟩, ⟨38, true, (348373/1000000)⟩, ⟨28, true, (180267/500000)⟩, ⟨24, true, (107583/250000)⟩, ⟨78, true, (167401/1000000)⟩, ⟨168, true, (74051/500000)⟩, ⟨267, true, (10539/100000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 31, [83, 5, 38], ⟨58, true, (442019/1000000)⟩⟩, ⟨.polynomial 77, [31, 16, 64], ⟨69, true, (80697/250000)⟩⟩, ⟨.polynomial 32, [7, 17, 19], ⟨89, true, (100647/250000)⟩⟩, ⟨.polynomial 80, [79, 10, 43], ⟨247, true, (352659/1000000)⟩⟩, ⟨.polynomial 33, [56, 23, 71], ⟨347, false, (635691/1000000)⟩⟩, ⟨.polynomial 38, [72, 13, 69], ⟨148, true, (86659/250000)⟩⟩, ⟨.polynomial 41, [32, 59], ⟨357, true, (96517/500000)⟩⟩, ⟨.polynomial 79, [30, 34], ⟨149, true, (35199/250000)⟩⟩]
def state74 : List Endpoint := [⟨149, true, (35199/250000)⟩, ⟨357, true, (96517/500000)⟩, ⟨148, true, (86659/250000)⟩, ⟨347, false, (635691/1000000)⟩, ⟨247, true, (352659/1000000)⟩, ⟨89, true, (100647/250000)⟩, ⟨69, true, (80697/250000)⟩, ⟨58, true, (442019/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 84, [48, 43], ⟨567, true, (97723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 85, 25, 42, 70, 66], ⟨56, false, (9254/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 19, 90, 43, 95, 87, 4], ⟨146, true, (45707/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 20, 91, 44, 95, 7, 19], ⟨467, true, (77223/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 21, 92, 45, 94, 32, 76], ⟨167, true, (103183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 6, 96, 44, 71, 64], ⟨378, false, (97629/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [72, 50, 94, 27, 42, 89, 83], ⟨456, true, (37623/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 51, 95, 28, 15, 40, 37], ⟨469, true, (59711/250000)⟩⟩]
def state75 : List Endpoint := [⟨469, true, (59711/250000)⟩, ⟨456, true, (37623/250000)⟩, ⟨378, false, (97629/200000)⟩, ⟨167, true, (103183/1000000)⟩, ⟨467, true, (77223/500000)⟩, ⟨146, true, (45707/125000)⟩, ⟨56, false, (9254/15625)⟩, ⟨567, true, (97723/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [72, 34, 31, 100, 96, 82, 27], ⟨678, true, (101999/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 47, 100, 98, 82, 40], ⟨179, true, (64771/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 81, 33, 48, 46, 3, 86], ⟨457, true, (17033/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [56, 82, 34, 49, 18, 31, 40], ⟨578, true, (4549/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 9, 54, 96, 63, 94], ⟨346, true, (118737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [65, 9, 28, 97, 107, 106, 103], ⟨16, true, (126143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [66, 10, 29, 98, 100, 95, 46], ⟨368, true, (129373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [75, 12, 33, 2, 76, 68], ⟨456, false, (374959/1000000)⟩⟩]
def state76 : List Endpoint := [⟨456, false, (374959/1000000)⟩, ⟨368, true, (129373/1000000)⟩, ⟨16, true, (126143/1000000)⟩, ⟨346, true, (118737/1000000)⟩, ⟨578, true, (4549/25000)⟩, ⟨457, true, (17033/125000)⟩, ⟨179, true, (64771/500000)⟩, ⟨678, true, (101999/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 12, 96, 3, 65, 101, 44], ⟨126, true, (101361/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 8, 2, 97, 112, 57, 28], ⟨26, true, (81869/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [53, 13, 14, 93, 100, 36], ⟨137, true, (147813/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [75, 91, 35, 94, 31, 113, 30], ⟨27, true, (33541/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [75, 45, 10, 92, 70, 30, 29], ⟨37, true, (95073/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [76, 46, 11, 93, 7, 109, 27], ⟨67, true, (130497/1000000)⟩⟩, ⟨.polynomial 45, [4, 46, 106], ⟨24, true, (430477/1000000)⟩⟩, ⟨.polynomial 81, [5, 111, 40], ⟨28, true, (360679/1000000)⟩⟩]
def state77 : List Endpoint := [⟨28, true, (360679/1000000)⟩, ⟨24, true, (430477/1000000)⟩, ⟨67, true, (130497/1000000)⟩, ⟨37, true, (95073/500000)⟩, ⟨27, true, (33541/200000)⟩, ⟨137, true, (147813/1000000)⟩, ⟨26, true, (81869/500000)⟩, ⟨126, true, (101361/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨28, true, (360679/1000000)⟩, ⟨24, true, (430477/1000000)⟩, ⟨67, true, (130497/1000000)⟩, ⟨37, true, (95073/500000)⟩, ⟨27, true, (33541/200000)⟩, ⟨137, true, (147813/1000000)⟩, ⟨26, true, (81869/500000)⟩, ⟨126, true, (101361/500000)⟩, ⟨456, false, (374959/1000000)⟩, ⟨368, true, (129373/1000000)⟩, ⟨16, true, (126143/1000000)⟩, ⟨346, true, (118737/1000000)⟩, ⟨578, true, (4549/25000)⟩, ⟨457, true, (17033/125000)⟩, ⟨179, true, (64771/500000)⟩, ⟨678, true, (101999/1000000)⟩, ⟨469, true, (59711/250000)⟩, ⟨167, true, (103183/1000000)⟩, ⟨467, true, (77223/500000)⟩, ⟨149, true, (35199/250000)⟩, ⟨148, true, (86659/250000)⟩, ⟨89, true, (100647/250000)⟩, ⟨78, true, (167401/1000000)⟩, ⟨168, true, (74051/500000)⟩, ⟨136, true, (9569/62500)⟩, ⟨689, true, (86539/500000)⟩, ⟨36, true, (63009/500000)⟩, ⟨269, true, (146727/1000000)⟩, ⟨79, true, (99313/1000000)⟩, ⟨46, true, (173739/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 24, 26, 29, 37, 38, 42, 43, 45, 46, 47, 48, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 46, [26, 29, 11], ⟨34, true, (209247/500000)⟩⟩, ⟨.polynomial 47, [47, 68, 10], ⟨36, false, (171387/500000)⟩⟩, ⟨.polynomial 48, [5, 30, 60], ⟨39, true, (382459/1000000)⟩⟩, ⟨.polynomial 49, [74, 73, 16], ⟨45, true, (40283/125000)⟩⟩, ⟨.polynomial 51, [74, 26, 16], ⟨58, true, (442361/1000000)⟩⟩, ⟨.polynomial 52, [7, 33, 56], ⟨69, true, (32281/100000)⟩⟩, ⟨.polynomial 53, [49, 69, 13], ⟨146, false, (580773/1000000)⟩⟩, ⟨.polynomial 54, [70, 34, 23], ⟨249, true, (478571/1000000)⟩⟩]
def state78 : List Endpoint := [⟨249, true, (478571/1000000)⟩, ⟨146, false, (580773/1000000)⟩, ⟨69, true, (32281/100000)⟩, ⟨58, true, (442361/1000000)⟩, ⟨45, true, (40283/125000)⟩, ⟨39, true, (382459/1000000)⟩, ⟨36, false, (171387/500000)⟩, ⟨34, true, (209247/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 55, [19, 68, 26], ⟨347, true, (366183/1000000)⟩⟩, ⟨.polynomial 56, [20, 68, 25], ⟨349, true, (450581/1000000)⟩⟩, ⟨.polynomial 57, [34, 19, 33], ⟨138, true, (430579/1000000)⟩⟩, ⟨.polynomial 58, [16, 69, 25], ⟨139, true, (74071/200000)⟩⟩, ⟨.polynomial 59, [72, 21, 27], ⟨378, true, (81093/250000)⟩⟩, ⟨.polynomial 60, [22, 72, 38], ⟨389, true, (395451/1000000)⟩⟩, ⟨.polynomial 63, [31, 28, 65], ⟨169, true, (13029/40000)⟩⟩, ⟨.polynomial 82, [89, 74, 12, 81, 13], ⟨239, true, (128999/1000000)⟩⟩]
def state79 : List Endpoint := [⟨239, true, (128999/1000000)⟩, ⟨169, true, (13029/40000)⟩, ⟨389, true, (395451/1000000)⟩, ⟨378, true, (81093/250000)⟩, ⟨139, true, (74071/200000)⟩, ⟨138, true, (430579/1000000)⟩, ⟨349, true, (450581/1000000)⟩, ⟨347, true, (366183/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 7, [48, 36, 80, 77, 56], ⟨248, true, (116391/1000000)⟩⟩, ⟨.polynomial 65, [74, 36, 73, 37, 51], ⟨489, true, (148141/1000000)⟩⟩, ⟨.polynomial 66, [14, 71, 53, 74, 52], ⟨59, true, (127203/1000000)⟩⟩, ⟨.polynomial 68, [83, 36, 26, 74, 12], ⟨127, true, (155761/1000000)⟩⟩, ⟨.polynomial 69, [82, 37, 44, 75, 13], ⟨137, true, (18477/125000)⟩⟩, ⟨.polynomial 71, [12, 2, 79, 17, 11, 91, 68], ⟨479, true, (27029/200000)⟩⟩, ⟨.polynomial 72, [9, 3, 8, 92, 80, 17, 69], ⟨789, true, (13597/100000)⟩⟩, ⟨.polynomial 12, [85, 90, 43, 49, 84, 33, 61], ⟨46, true, (21731/125000)⟩⟩]
def state80 : List Endpoint := [⟨46, true, (21731/125000)⟩, ⟨789, true, (13597/100000)⟩, ⟨479, true, (27029/200000)⟩, ⟨137, true, (18477/125000)⟩, ⟨127, true, (155761/1000000)⟩, ⟨59, true, (127203/1000000)⟩, ⟨489, true, (148141/1000000)⟩, ⟨248, true, (116391/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 73, [77, 95, 43, 94, 80, 93, 58], ⟨79, true, (2483/25000)⟩⟩, ⟨.polynomial 83, [91, 46, 84, 25, 9, 92, 71], ⟨269, true, (14683/100000)⟩⟩, ⟨.polynomial 13, [85, 27, 20, 58, 23, 89, 68], ⟨36, true, (15759/125000)⟩⟩, ⟨.polynomial 16, [94, 19, 48, 90, 21, 10, 77], ⟨689, true, (173217/1000000)⟩⟩, ⟨.polynomial 17, [13, 60, 87, 92, 16, 91, 70], ⟨136, true, (153109/1000000)⟩⟩, ⟨.polynomial 74, [49, 95, 18, 92, 90, 36, 69], ⟨268, true, (4159/40000)⟩⟩, ⟨.polynomial 19, [85, 16, 82, 20, 50, 88, 67], ⟨478, true, (643/4000)⟩⟩, ⟨.polynomial 23, [63, 48, 95, 91, 61, 49, 71], ⟨267, true, (105413/1000000)⟩⟩]
def state81 : List Endpoint := [⟨267, true, (105413/1000000)⟩, ⟨478, true, (643/4000)⟩, ⟨268, true, (4159/40000)⟩, ⟨136, true, (153109/1000000)⟩, ⟨689, true, (173217/1000000)⟩, ⟨36, true, (15759/125000)⟩, ⟨269, true, (14683/100000)⟩, ⟨79, true, (2483/25000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨267, true, (105413/1000000)⟩, ⟨478, true, (643/4000)⟩, ⟨268, true, (4159/40000)⟩, ⟨136, true, (153109/1000000)⟩, ⟨689, true, (173217/1000000)⟩, ⟨36, true, (15759/125000)⟩, ⟨269, true, (14683/100000)⟩, ⟨79, true, (2483/25000)⟩, ⟨46, true, (21731/125000)⟩, ⟨789, true, (13597/100000)⟩, ⟨479, true, (27029/200000)⟩, ⟨137, true, (18477/125000)⟩, ⟨127, true, (155761/1000000)⟩, ⟨489, true, (148141/1000000)⟩, ⟨169, true, (13029/40000)⟩, ⟨378, true, (81093/250000)⟩, ⟨349, true, (450581/1000000)⟩, ⟨347, true, (366183/1000000)⟩, ⟨34, true, (209247/500000)⟩, ⟨67, true, (130497/1000000)⟩, ⟨37, true, (95073/500000)⟩, ⟨27, true, (33541/200000)⟩, ⟨26, true, (81869/500000)⟩, ⟨126, true, (101361/500000)⟩, ⟨456, false, (374959/1000000)⟩, ⟨368, true, (129373/1000000)⟩, ⟨467, true, (77223/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 22, 23, 31, 34, 35, 36, 38, 39, 40, 41, 50, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 24, [57, 60, 65, 2, 66, 49, 45], ⟨168, true, (29623/200000)⟩⟩, ⟨.polynomial 26, [19, 48, 66, 16, 29, 2, 36], ⟨78, true, (10467/62500)⟩⟩, ⟨.polynomial 75, [24, 62, 4], ⟨28, true, (360713/1000000)⟩⟩, ⟨.polynomial 29, [8, 63, 28], ⟨38, true, (69689/200000)⟩⟩, ⟨.polynomial 76, [24, 11, 55], ⟨39, true, (191233/500000)⟩⟩, ⟨.polynomial 30, [69, 12, 15], ⟨49, true, (65493/200000)⟩⟩, ⟨.polynomial 77, [25, 13, 52], ⟨69, true, (322817/1000000)⟩⟩, ⟨.polynomial 32, [5, 14, 16], ⟨89, true, (201381/500000)⟩⟩]
def state82 : List Endpoint := [⟨89, true, (201381/500000)⟩, ⟨69, true, (322817/1000000)⟩, ⟨49, true, (65493/200000)⟩, ⟨39, true, (191233/500000)⟩, ⟨38, true, (69689/200000)⟩, ⟨28, true, (360713/1000000)⟩, ⟨78, true, (10467/62500)⟩, ⟨168, true, (29623/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 80, [64, 8, 34], ⟨247, true, (352859/1000000)⟩⟩, ⟨.polynomial 33, [44, 20, 59], ⟨347, false, (635679/1000000)⟩⟩, ⟨.polynomial 38, [60, 11, 57], ⟨148, true, (1387/4000)⟩⟩, ⟨.polynomial 41, [28, 47], ⟨357, true, (96567/500000)⟩⟩, ⟨.polynomial 84, [38, 36], ⟨567, true, (97837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [58, 69, 21, 35, 57, 53], ⟨56, false, (592251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 16, 74, 36, 79, 71, 3], ⟨146, true, (73141/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 17, 75, 37, 79, 6, 16], ⟨467, true, (4829/31250)⟩⟩]
def state83 : List Endpoint := [⟨467, true, (4829/31250)⟩, ⟨146, true, (73141/200000)⟩, ⟨56, false, (592251/1000000)⟩, ⟨567, true, (97837/1000000)⟩, ⟨357, true, (96567/500000)⟩, ⟨148, true, (1387/4000)⟩, ⟨347, false, (635679/1000000)⟩, ⟨247, true, (352859/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [58, 4, 79, 36, 57, 50], ⟨378, false, (24407/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 42, 77, 22, 11, 33, 30], ⟨469, true, (238961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [57, 28, 25, 82, 78, 67, 22], ⟨678, true, (20403/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 38, 82, 80, 67, 33], ⟨179, true, (16193/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 5, 43, 76, 49, 75], ⟨346, true, (118743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [51, 5, 21, 77, 87, 86, 83], ⟨16, true, (2523/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 6, 22, 78, 80, 76, 37], ⟨368, true, (129381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [13, 7, 76, 2, 50, 80, 35], ⟨126, true, (101363/500000)⟩⟩]
def state84 : List Endpoint := [⟨126, true, (101363/500000)⟩, ⟨368, true, (129381/1000000)⟩, ⟨16, true, (2523/20000)⟩, ⟨346, true, (118743/1000000)⟩, ⟨179, true, (16193/125000)⟩, ⟨678, true, (20403/200000)⟩, ⟨469, true, (238961/1000000)⟩, ⟨378, false, (24407/50000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨126, true, (101363/500000)⟩, ⟨368, true, (129381/1000000)⟩, ⟨16, true, (2523/20000)⟩, ⟨346, true, (118743/1000000)⟩, ⟨179, true, (16193/125000)⟩, ⟨678, true, (20403/200000)⟩, ⟨469, true, (238961/1000000)⟩, ⟨378, false, (24407/50000)⟩, ⟨467, true, (4829/31250)⟩, ⟨148, true, (1387/4000)⟩, ⟨89, true, (201381/500000)⟩, ⟨69, true, (322817/1000000)⟩, ⟨39, true, (191233/500000)⟩, ⟨38, true, (69689/200000)⟩, ⟨28, true, (360713/1000000)⟩, ⟨168, true, (29623/200000)⟩, ⟨136, true, (153109/1000000)⟩, ⟨689, true, (173217/1000000)⟩, ⟨269, true, (14683/100000)⟩, ⟨79, true, (2483/25000)⟩, ⟨46, true, (21731/125000)⟩, ⟨789, true, (13597/100000)⟩, ⟨27, true, (33541/200000)⟩, ⟨13, true, (108049/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 16, 17, 19, 20, 21, 23, 27, 28, 30, 31, 32, 33, 45, 52, 53, 55, 56, 57, 59, 61, 62, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 90, 91] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [7, 5, 1, 40, 51, 22, 14], ⟨26, true, (40951/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [27, 22, 5, 35, 24, 14, 13], ⟨37, true, (23771/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [28, 23, 6, 36, 4, 48, 13], ⟨67, true, (130507/1000000)⟩⟩, ⟨.polynomial 45, [2, 23, 46], ⟨24, true, (107663/250000)⟩⟩, ⟨.polynomial 48, [2, 23, 42], ⟨39, true, (47811/125000)⟩⟩, ⟨.polynomial 52, [2, 24, 38], ⟨69, true, (322827/1000000)⟩⟩, ⟨.polynomial 54, [49, 24, 12], ⟨249, true, (478791/1000000)⟩⟩, ⟨.polynomial 55, [10, 47, 15], ⟨347, true, (366271/1000000)⟩⟩]
def state85 : List Endpoint := [⟨347, true, (366271/1000000)⟩, ⟨249, true, (478791/1000000)⟩, ⟨69, true, (322827/1000000)⟩, ⟨39, true, (47811/125000)⟩, ⟨24, true, (107663/250000)⟩, ⟨67, true, (130507/1000000)⟩, ⟨37, true, (23771/125000)⟩, ⟨26, true, (40951/250000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 56, [11, 47, 14], ⟨349, true, (28169/62500)⟩⟩, ⟨.polynomial 57, [25, 10, 24], ⟨138, true, (86121/200000)⟩⟩, ⟨.polynomial 60, [11, 49, 27], ⟨389, true, (197799/500000)⟩⟩, ⟨.polynomial 7, [35, 20, 55, 52, 39], ⟨248, true, (23281/200000)⟩⟩, ⟨.polynomial 13, [51, 8, 6, 36, 7, 55, 41], ⟨36, true, (7881/62500)⟩⟩, ⟨.polynomial 16, [59, 6, 23, 56, 7, 1, 45], ⟨689, true, (173279/1000000)⟩⟩, ⟨.polynomial 74, [23, 59, 4, 57, 55, 14, 42], ⟨268, true, (103991/1000000)⟩⟩, ⟨.polynomial 19, [52, 4, 49, 6, 24, 53, 42], ⟨478, true, (80401/500000)⟩⟩]
def state86 : List Endpoint := [⟨478, true, (80401/500000)⟩, ⟨268, true, (103991/1000000)⟩, ⟨689, true, (173279/1000000)⟩, ⟨36, true, (7881/62500)⟩, ⟨248, true, (23281/200000)⟩, ⟨389, true, (197799/500000)⟩, ⟨138, true, (86121/200000)⟩, ⟨349, true, (28169/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨478, true, (80401/500000)⟩, ⟨268, true, (103991/1000000)⟩, ⟨689, true, (173279/1000000)⟩, ⟨36, true, (7881/62500)⟩, ⟨349, true, (28169/62500)⟩, ⟨347, true, (366271/1000000)⟩, ⟨26, true, (40951/250000)⟩, ⟨126, true, (101363/500000)⟩, ⟨368, true, (129381/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨124, false, (220/251)⟩, ⟨28, false, (143839727/251000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 7, 8, 15, 16, 17, 40, 41, 46, 47, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 75, [6, 23, 1], ⟨28, true, (72159/200000)⟩⟩, ⟨.polynomial 29, [4, 24, 9], ⟨38, true, (348477/1000000)⟩⟩, ⟨.polynomial 85, [10, 19, 4], ⟨389, true, (19783/50000)⟩⟩, ⟨.polynomial 38, [19, 3, 16], ⟨148, true, (173401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [16, 5, 27, 10, 30, 25, 0], ⟨146, true, (11429/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [16, 0, 12, 25, 14, 24], ⟨346, true, (59373/500000)⟩⟩]
def state87 : List Endpoint := [⟨346, true, (59373/500000)⟩, ⟨146, true, (11429/31250)⟩, ⟨148, true, (173401/500000)⟩, ⟨389, true, (19783/50000)⟩, ⟨38, true, (348477/1000000)⟩, ⟨28, true, (72159/200000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-348477/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-173401/500000),[])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-59373/500000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-366271/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-11429/31250),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor21 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-72159/200000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-19783/50000),[])]
def factor30 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-28169/62500),[])]
def factor31 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor32 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (348477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((348477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (173401/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((173401/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (59373/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((59373/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (366271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((366271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (11429/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((11429/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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
  · have he := hb (⟨28, true, (72159/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((72159/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨389, true, (19783/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((19783/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (28169/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((28169/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((673/5000),(286783/500000)), ((62763/500000),(286783/500000)), ((264813/500000),(17447/20000)), ((66573/125000),(17447/20000)), ((66573/125000),(17447/20000)), ((66573/125000),(875481/1000000)), ((104637/250000),(384419/500000)), ((124519/1000000),(461873/1000000)), ((125493/1000000),(113489/200000)), ((105343/250000),(391201/500000)), ((714377/1000000),1), ((36239/250000),(263677/500000)), ((62763/500000),(8909/15625)), ((714377/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((32027/62500),(437509/500000)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((49259/125000),(26149/31250)), ((99/800),(296653/500000)), ((31/251),(284429/500000)), ((313149/1000000),(156699/200000)), ((10882/15625),1), ((132391/1000000),(529693/1000000)), ((31/251),(31657/55000)), ((10882/15625),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(132391/1000000)⟩, ⟨1,2,false,(437509/500000)⟩, ⟨2,11,false,(529693/1000000)⟩, ⟨3,3,true,(262893/500000)⟩, ⟨4,7,true,(99/800)⟩, ⟨5,6,false,(437509/500000)⟩, ⟨6,6,false,(26149/31250)⟩, ⟨7,8,false,(284429/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((99/800),(31657/55000)), ((31/251),(31657/55000)), ((13009/25000),(437509/500000)), ((262893/500000),(220/251)), ((13009/25000),(437509/500000)), ((262893/500000),(220/251)), ((49259/125000),(784547/1000000)), ((99/800),(477997/1000000)), ((31/251),(284429/500000)), ((168501/500000),(156699/200000)), ((10882/15625),1), ((132391/1000000),(529693/1000000)), ((31/251),(31657/55000)), ((10882/15625),1)]
def cutGroup1 : List Cut := [⟨8,7,false,(510767/1000000)⟩, ⟨9,7,false,(477997/1000000)⟩, ⟨10,6,false,(784547/1000000)⟩, ⟨11,9,true,(168501/500000)⟩, ⟨12,5,true,(262893/500000)⟩, ⟨13,2,true,(13009/25000)⟩, ⟨13,4,false,(437509/500000)⟩, ⟨14,0,true,(99/800)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((99/800),(287433/500000)), ((30897/250000),(287433/500000)), ((13009/25000),(437509/500000)), ((262893/500000),(437509/500000)), ((262893/500000),(437509/500000)), ((262893/500000),(701/800)), ((49259/125000),(784547/1000000)), ((99/800),(477997/1000000)), ((31/251),(284429/500000)), ((168501/500000),(156699/200000)), ((10882/15625),1), ((132391/1000000),(529693/1000000)), ((30897/250000),(31657/55000)), ((10882/15625),1)]
def cutGroup2 : List Cut := [⟨15,3,false,(701/800)⟩, ⟨16,5,false,(701/800)⟩, ⟨17,12,true,(30897/250000)⟩, ⟨18,1,true,(30897/250000)⟩, ⟨19,3,false,(437509/500000)⟩, ⟨19,4,true,(262893/500000)⟩, ⟨20,1,false,(287433/500000)⟩, ⟨21,0,false,(287433/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((132411/1000000),(287433/500000)), ((125027/1000000),(287433/500000)), ((13009/25000),(437509/500000)), ((262893/500000),(437509/500000)), ((262893/500000),(437509/500000)), ((262893/500000),(701/800)), ((81489/200000),(784547/1000000)), ((99/800),(477997/1000000)), ((31/251),(284429/500000)), ((103231/250000),(156699/200000)), ((351461/500000),1), ((139803/1000000),(529693/1000000)), ((30897/250000),(31657/55000)), ((351461/500000),1)]
def cutGroup3 : List Cut := [⟨22,6,true,(81489/200000)⟩, ⟨23,9,true,(103231/250000)⟩, ⟨24,10,true,(351461/500000)⟩, ⟨24,13,true,(351461/500000)⟩, ⟨25,0,true,(30941/250000)⟩, ⟨26,0,true,(132411/1000000)⟩, ⟨27,1,true,(125027/1000000)⟩, ⟨0,11,true,(139803/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((132411/1000000),(287433/500000)), ((125027/1000000),(287433/500000)), ((13009/25000),(873507/1000000)), ((264813/500000),(437509/500000)), ((262893/500000),(437509/500000)), ((262893/500000),(701/800)), ((81489/200000),(784547/1000000)), ((99/800),(477997/1000000)), ((31/251),(284429/500000)), ((103231/250000),(156699/200000)), ((353307/500000),1), ((139803/1000000),(264289/500000)), ((125027/1000000),(287697/500000)), ((351461/500000),1)]
def cutGroup4 : List Cut := [⟨28,12,true,(125027/1000000)⟩, ⟨1,2,false,(873507/1000000)⟩, ⟨1,10,true,(175819/250000)⟩, ⟨29,10,true,(353307/500000)⟩, ⟨30,12,false,(287697/500000)⟩, ⟨31,3,true,(526011/1000000)⟩, ⟨2,11,false,(264289/500000)⟩, ⟨3,3,true,(264813/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((132411/1000000),(287433/500000)), ((125027/1000000),(287433/500000)), ((13009/25000),(873507/1000000)), ((264813/500000),(437509/500000)), ((262893/500000),(437509/500000)), ((264813/500000),(875999/1000000)), ((81489/200000),(770929/1000000)), ((124251/1000000),(463007/1000000)), ((125069/1000000),(568183/1000000)), ((103231/250000),(782877/1000000)), ((353307/500000),1), ((139803/1000000),(264289/500000)), ((125027/1000000),(287697/500000)), ((351461/500000),1)]
def cutGroup5 : List Cut := [⟨32,5,false,(875999/1000000)⟩, ⟨4,7,true,(124251/1000000)⟩, ⟨33,8,true,(125069/1000000)⟩, ⟨7,8,false,(568183/1000000)⟩, ⟨34,9,false,(782877/1000000)⟩, ⟨9,7,false,(463007/1000000)⟩, ⟨10,6,false,(770929/1000000)⟩, ⟨12,5,true,(264813/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132411/1000000),(287433/500000)), ((125111/1000000),(574131/1000000)), ((262893/500000),(873507/1000000)), ((264813/500000),(873507/1000000)), ((264813/500000),(873507/1000000)), ((264813/500000),(875749/1000000)), ((81489/200000),(770929/1000000)), ((124251/1000000),(463007/1000000)), ((125069/1000000),(568183/1000000)), ((103231/250000),(782877/1000000)), ((353307/500000),1), ((139803/1000000),(264289/500000)), ((125111/1000000),(287697/500000)), ((351461/500000),1)]
def cutGroup6 : List Cut := [⟨13,2,true,(262893/500000)⟩, ⟨13,4,false,(873507/1000000)⟩, ⟨16,5,false,(875749/1000000)⟩, ⟨17,12,true,(125111/1000000)⟩, ⟨18,1,true,(125111/1000000)⟩, ⟨19,3,false,(873507/1000000)⟩, ⟨19,4,true,(264813/500000)⟩, ⟨20,1,false,(574131/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((673/5000),(574131/1000000)), ((3137/25000),(574131/1000000)), ((262893/500000),(873507/1000000)), ((264813/500000),(873507/1000000)), ((264813/500000),(873507/1000000)), ((264813/500000),(875749/1000000)), ((411719/1000000),(770929/1000000)), ((124251/1000000),(463007/1000000)), ((125069/1000000),(568183/1000000)), ((208899/500000),(782877/1000000)), ((707491/1000000),1), ((36239/250000),(264289/500000)), ((125111/1000000),(287697/500000)), ((707491/1000000),1)]
def cutGroup7 : List Cut := [⟨21,0,false,(574131/1000000)⟩, ⟨22,6,true,(411719/1000000)⟩, ⟨23,9,true,(208899/500000)⟩, ⟨24,10,true,(707491/1000000)⟩, ⟨24,13,true,(707491/1000000)⟩, ⟨26,0,true,(673/5000)⟩, ⟨27,1,true,(3137/25000)⟩, ⟨0,11,true,(36239/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((673/5000),(574131/1000000)), ((3137/25000),(574131/1000000)), ((262893/500000),(17447/20000)), ((66573/125000),(873507/1000000)), ((264813/500000),(873507/1000000)), ((264813/500000),(875673/1000000)), ((411719/1000000),(770929/1000000)), ((124251/1000000),(463007/1000000)), ((125069/1000000),(568183/1000000)), ((208899/500000),(782877/1000000)), ((710947/1000000),1), ((36239/250000),(263677/500000)), ((3137/25000),(8909/15625)), ((707491/1000000),1)]
def cutGroup8 : List Cut := [⟨28,12,true,(3137/25000)⟩, ⟨1,2,false,(17447/20000)⟩, ⟨1,10,true,(710947/1000000)⟩, ⟨30,12,false,(8909/15625)⟩, ⟨31,3,true,(530077/1000000)⟩, ⟨2,11,false,(263677/500000)⟩, ⟨3,3,true,(66573/125000)⟩, ⟨32,5,false,(875673/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((673/5000),(574131/1000000)), ((3137/25000),(574131/1000000)), ((264813/500000),(17447/20000)), ((66573/125000),(873507/1000000)), ((264813/500000),(873507/1000000)), ((66573/125000),(875673/1000000)), ((411719/1000000),(384419/500000)), ((124519/1000000),(461873/1000000)), ((125493/1000000),(113489/200000)), ((208899/500000),(391201/500000)), ((710947/1000000),1), ((36239/250000),(263677/500000)), ((3137/25000),(8909/15625)), ((707491/1000000),1)]
def cutGroup9 : List Cut := [⟨4,7,true,(124519/1000000)⟩, ⟨33,8,true,(125493/1000000)⟩, ⟨7,8,false,(113489/200000)⟩, ⟨34,9,false,(391201/500000)⟩, ⟨9,7,false,(461873/1000000)⟩, ⟨10,6,false,(384419/500000)⟩, ⟨12,5,true,(66573/125000)⟩, ⟨13,2,true,(264813/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((673/5000),(286783/500000)), ((62763/500000),(286783/500000)), ((264813/500000),(17447/20000)), ((66573/125000),(17447/20000)), ((66573/125000),(17447/20000)), ((66573/125000),(875481/1000000)), ((411719/1000000),(384419/500000)), ((124519/1000000),(461873/1000000)), ((125493/1000000),(113489/200000)), ((208899/500000),(391201/500000)), ((710947/1000000),1), ((36239/250000),(263677/500000)), ((62763/500000),(8909/15625)), ((707491/1000000),1)]
def cutGroup10 : List Cut := [⟨13,4,false,(17447/20000)⟩, ⟨16,5,false,(875481/1000000)⟩, ⟨17,12,true,(62763/500000)⟩, ⟨18,1,true,(62763/500000)⟩, ⟨19,3,false,(17447/20000)⟩, ⟨19,4,true,(66573/125000)⟩, ⟨20,1,false,(286783/500000)⟩, ⟨21,0,false,(286783/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,6,true,(104637/250000)⟩, ⟨23,9,true,(105343/250000)⟩, ⟨24,10,true,(714377/1000000)⟩, ⟨24,13,true,(714377/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((30393958931/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14015323437/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((8514590661/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((8036931113/125000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7538785623/500000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((4571572703/125000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7241691833/100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-975010433/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb18 := (Bracket.fact (3,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb19 := (Bracket.fact (8,1,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb19 = some (Bracket.fact (6,2,9) false))
  let tb20 := (Bracket.fact (6,2,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (2689188213/3906250000)⟩, ⟨158, false, (4027816429/5000000000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨389, false, (3417388757/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨135, false, (17447/20000)⟩, ⟨134, false, (436911370497/500000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨245, false, (41105088883/62500000000)⟩, ⟨58, false, (26871392503/31250000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨14, false, (740881/1000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨39, false, (2079193449/2500000000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨34, false, (521381389/625000000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15773315063/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (1325060367/2500000000)⟩, ⟨34, true, (5396604281/15625000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (2689188213/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((2689188213/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (4027816429/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((4027816429/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (58427/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((58427/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (728288285613/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((728288285613/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (3417388757/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((3417388757/5000000000))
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
    cap_seed hs (3,5,8) false (58743152519/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((58743152519/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (17447/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((17447/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (436911370497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((436911370497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (29299913533/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((29299913533/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (7147006753/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((7147006753/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437237/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437543989047/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437543989047/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41105088883/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41105088883/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (26871392503/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((26871392503/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (12741291569/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((12741291569/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (740881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((740881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2552500349/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2552500349/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2079193449/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2079193449/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (68636365411/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((68636365411/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (17447/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((17447/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (521381389/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((521381389/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (286554853/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((286554853/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (70970649061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((70970649061/125000000000))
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
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (15773315063/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15773315063/125000000000))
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
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (2553/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-2553/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (103618611/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-103618611/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (1325060367/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-1325060367/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (5396604281/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5396604281/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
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
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (6,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 55, 42], ⟨347, false, (687823/1000000)⟩⟩, ⟨.polynomial 1, [92, 81, 90, 83, 27], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [90, 81, 89, 83, 20], ⟨37, true, (124591/1000000)⟩⟩, ⟨.polynomial 3, [96, 68, 94, 73, 29], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [95, 67, 93, 69, 30], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 5, [92, 62, 90, 65, 27], ⟨358, true, (5089/50000)⟩⟩, ⟨.polynomial 6, [2, 63, 73, 65, 12], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 7, [0, 50, 71, 66, 20], ⟨346, true, (21627/200000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (21627/200000)⟩, ⟨234, true, (21567/200000)⟩, ⟨358, true, (5089/50000)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (124591/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨347, false, (687823/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 49, 73, 65, 17], ⟨248, true, (108291/1000000)⟩⟩, ⟨.polynomial 9, [100, 68, 91, 5, 22], ⟨13, true, (107573/1000000)⟩⟩, ⟨.polynomial 10, [75, 40, 5, 52, 13], ⟨127, true, (15757/125000)⟩⟩, ⟨.polynomial 11, [70, 48, 64, 57, 19], ⟨149, true, (14293/125000)⟩⟩, ⟨.polynomial 12, [71, 42, 66, 54, 15], ⟨137, true, (15531/125000)⟩⟩, ⟨.polynomial 13, [72, 87, 54, 99, 70, 91, 19], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 14, [64, 106, 87, 7, 98, 78, 26], ⟨36, true, (93747/1000000)⟩⟩, ⟨.polynomial 15, [93, 6, 89, 80, 13, 79, 41], ⟨168, true, (125029/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (125029/1000000)⟩, ⟨36, true, (93747/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (15531/125000)⟩, ⟨149, true, (14293/125000)⟩, ⟨127, true, (15757/125000)⟩, ⟨13, true, (107573/1000000)⟩, ⟨248, true, (108291/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [90, 78, 87, 80, 89, 7, 42], ⟨689, true, (23799/200000)⟩⟩, ⟨.polynomial 17, [48, 10, 67, 82, 70, 81, 29], ⟨136, true, (68941/500000)⟩⟩, ⟨.polynomial 18, [83, 70, 61, 86, 82, 5, 17], ⟨126, true, (74179/500000)⟩⟩, ⟨.polynomial 19, [61, 66, 49, 75, 60, 67, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [69, 8, 67, 62, 68, 61, 29], ⟨789, true, (19179/200000)⟩⟩, ⟨.polynomial 21, [13, 51, 73, 62, 79, 5, 27], ⟨467, true, (51367/500000)⟩⟩, ⟨.polynomial 22, [14, 50, 72, 63, 78, 6, 28], ⟨469, true, (131883/1000000)⟩⟩, ⟨.polynomial 23, [16, 55, 88, 75, 19, 1, 32], ⟨267, true, (97809/1000000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (97809/1000000)⟩, ⟨469, true, (131883/1000000)⟩, ⟨467, true, (51367/500000)⟩, ⟨789, true, (19179/200000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (74179/500000)⟩, ⟨136, true, (68941/500000)⟩, ⟨689, true, (23799/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 98, 106, 85, 115, 64, 50], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 25, [85, 99, 108, 76, 112, 65, 47], ⟨568, true, (52211/500000)⟩⟩, ⟨.polynomial 26, [19, 57, 91, 76, 22, 3, 35], ⟨269, true, (124301/1000000)⟩⟩, ⟨.polynomial 27, [115, 57, 109, 76, 17, 7, 36], ⟨78, true, (139727/1000000)⟩⟩, ⟨.polynomial 28, [88, 57, 74, 76, 87, 62, 36], ⟨479, true, (101047/1000000)⟩⟩, ⟨.polynomial 29, [119, 15, 93], ⟨24, true, (164839/500000)⟩⟩, ⟨.polynomial 30, [15, 104, 81], ⟨38, true, (279747/1000000)⟩⟩, ⟨.polynomial 31, [28, 103, 79], ⟨39, true, (310591/1000000)⟩⟩]
def state3 : List Endpoint := [⟨39, true, (310591/1000000)⟩, ⟨38, true, (279747/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨479, true, (101047/1000000)⟩, ⟨78, true, (139727/1000000)⟩, ⟨269, true, (124301/1000000)⟩, ⟨568, true, (52211/500000)⟩, ⟨168, true, (71839/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨39, true, (310591/1000000)⟩, ⟨38, true, (279747/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨479, true, (101047/1000000)⟩, ⟨78, true, (139727/1000000)⟩, ⟨269, true, (124301/1000000)⟩, ⟨568, true, (52211/500000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (97809/1000000)⟩, ⟨469, true, (131883/1000000)⟩, ⟨467, true, (51367/500000)⟩, ⟨789, true, (19179/200000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (74179/500000)⟩, ⟨136, true, (68941/500000)⟩, ⟨689, true, (23799/200000)⟩, ⟨36, true, (93747/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (15531/125000)⟩, ⟨149, true, (14293/125000)⟩, ⟨127, true, (15757/125000)⟩, ⟨13, true, (107573/1000000)⟩, ⟨346, true, (21627/200000)⟩, ⟨234, true, (21567/200000)⟩, ⟨358, true, (5089/50000)⟩, ⟨37, true, (124591/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨158, false, (4027816429/5000000000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨389, false, (3417388757/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨135, false, (17447/20000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨245, false, (41105088883/62500000000)⟩, ⟨58, false, (26871392503/31250000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨14, false, (740881/1000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨39, false, (2079193449/2500000000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15773315063/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (1325060367/2500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 62, 63, 65, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 80, 82, 83, 84, 89, 91, 92, 93, 96, 97, 98, 99, 101, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 119, 121, 122, 123, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [85, 78, 3], ⟨49, true, (287047/1000000)⟩⟩, ⟨.polynomial 33, [85, 5, 56], ⟨58, true, (325727/1000000)⟩⟩, ⟨.polynomial 34, [6, 80, 13], ⟨89, true, (164311/500000)⟩⟩, ⟨.polynomial 35, [25, 71, 13], ⟨347, true, (303869/1000000)⟩⟩, ⟨.polynomial 36, [26, 70, 13], ⟨349, true, (166509/500000)⟩⟩, ⟨.polynomial 37, [19, 72, 12], ⟨138, true, (2341/6250)⟩⟩, ⟨.polynomial 38, [73, 72, 21], ⟨389, true, (60999/200000)⟩⟩, ⟨.polynomial 39, [68, 19, 59], ⟨148, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨389, true, (60999/200000)⟩, ⟨138, true, (2341/6250)⟩, ⟨349, true, (166509/500000)⟩, ⟨347, true, (303869/1000000)⟩, ⟨89, true, (164311/500000)⟩, ⟨58, true, (325727/1000000)⟩, ⟨49, true, (287047/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [94, 51], ⟨15, true, (100789/1000000)⟩⟩, ⟨.polynomial 41, [5, 44], ⟨357, true, (82309/500000)⟩⟩, ⟨.polynomial 42, [2, 36], ⟨489, true, (3909/40000)⟩⟩, ⟨.polynomial 43, [34], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 44, [76], ⟨134, false, (436907/500000)⟩⟩, ⟨.polynomial 44, [83], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [64, 87, 31, 104, 63, 57], ⟨56, false, (592073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [65, 88, 32, 105, 62, 56], ⟨69, false, (26203/40000)⟩⟩]
def state5 : List Endpoint := [⟨69, false, (26203/40000)⟩, ⟨56, false, (592073/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (3909/40000)⟩, ⟨357, true, (82309/500000)⟩, ⟨15, true, (100789/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 89, 33, 106, 17, 92, 85], ⟨368, true, (11817/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [65, 89, 97, 107, 100, 37, 69], ⟨167, true, (49207/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [63, 1, 98, 34, 105, 89, 81], ⟨456, true, (138897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 2, 99, 35, 105, 89, 11], ⟨146, true, (352671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 3, 100, 36, 105, 16, 32], ⟨467, true, (132097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [66, 4, 101, 37, 20, 16, 10], ⟨469, true, (2229/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [67, 5, 102, 38, 19, 15], ⟨689, true, (6119/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [67, 88, 101, 48, 110, 94, 85], ⟨457, true, (117673/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (117673/1000000)⟩, ⟨689, true, (6119/50000)⟩, ⟨469, true, (2229/12500)⟩, ⟨467, true, (132097/1000000)⟩, ⟨146, true, (352671/1000000)⟩, ⟨456, true, (138897/1000000)⟩, ⟨167, true, (49207/500000)⟩, ⟨368, true, (11817/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [68, 89, 102, 49, 22, 48, 78], ⟨578, true, (24001/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [68, 1, 109, 110, 75, 64], ⟨247, false, (587197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [68, 87, 109, 111, 106, 86, 33], ⟨678, true, (99361/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [12, 83, 108, 111, 109, 84, 80], ⟨179, true, (24443/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [68, 3, 32, 112, 73, 61], ⟨378, false, (119211/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [13, 80, 107, 110, 116, 10, 91], ⟨457, true, (62961/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 81, 108, 111, 28, 36, 84], ⟨578, true, (127661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [69, 11, 44, 104, 78, 72, 113], ⟨69, false, (124247/200000)⟩⟩]
def state7 : List Endpoint := [⟨69, false, (124247/200000)⟩, ⟨578, true, (127661/1000000)⟩, ⟨457, true, (62961/500000)⟩, ⟨378, false, (119211/250000)⟩, ⟨179, true, (24443/200000)⟩, ⟨678, true, (99361/1000000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨578, true, (24001/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [70, 12, 45, 105, 55, 102], ⟨346, true, (117213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [71, 13, 46, 106, 21, 20], ⟨136, false, (192667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 14, 47, 107, 110, 103, 28], ⟨368, true, (61461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 15, 48, 108, 71, 63], ⟨169, false, (493307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [10, 15, 44, 109, 127, 122, 119], ⟨16, true, (123981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [24, 98, 55, 33, 129, 39, 128], ⟨27, true, (126653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [25, 99, 56, 34, 25], ⟨347, false, (328283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 18, 107, 6, 27, 113, 59], ⟨126, true, (38823/200000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (38823/200000)⟩, ⟨347, false, (328283/500000)⟩, ⟨27, true, (126653/1000000)⟩, ⟨16, true, (123981/1000000)⟩, ⟨169, false, (493307/1000000)⟩, ⟨368, true, (61461/500000)⟩, ⟨136, false, (192667/500000)⟩, ⟨346, true, (117213/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (38823/200000)⟩, ⟨27, true, (126653/1000000)⟩, ⟨16, true, (123981/1000000)⟩, ⟨169, false, (493307/1000000)⟩, ⟨368, true, (61461/500000)⟩, ⟨136, false, (192667/500000)⟩, ⟨346, true, (117213/1000000)⟩, ⟨69, false, (124247/200000)⟩, ⟨578, true, (127661/1000000)⟩, ⟨457, true, (62961/500000)⟩, ⟨378, false, (119211/250000)⟩, ⟨179, true, (24443/200000)⟩, ⟨678, true, (99361/1000000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨689, true, (6119/50000)⟩, ⟨469, true, (2229/12500)⟩, ⟨467, true, (132097/1000000)⟩, ⟨146, true, (352671/1000000)⟩, ⟨167, true, (49207/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨489, true, (3909/40000)⟩, ⟨357, true, (82309/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (2341/6250)⟩, ⟨89, true, (164311/500000)⟩, ⟨39, true, (310591/1000000)⟩, ⟨38, true, (279747/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨78, true, (139727/1000000)⟩, ⟨269, true, (124301/1000000)⟩, ⟨568, true, (52211/500000)⟩, ⟨168, true, (71839/500000)⟩, ⟨789, true, (19179/200000)⟩, ⟨136, true, (68941/500000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (15531/125000)⟩, ⟨149, true, (14293/125000)⟩, ⟨13, true, (107573/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨158, false, (4027816429/5000000000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨389, false, (3417388757/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨135, false, (17447/20000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨14, false, (740881/1000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15773315063/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (1325060367/2500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 26, 27, 29, 30, 31, 32, 34, 37, 40, 41, 42, 44, 45, 46, 47, 51, 54, 57, 58, 59, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 128, 129, 131, 132] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 69, 37, 22, 78, 73, 24], ⟨478, true, (65919/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 13, 5, 78, 98, 2, 96], ⟨26, true, (137951/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [47, 16, 78, 6, 30, 29], ⟨36, true, (93923/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [47, 67, 2, 74, 32, 99, 98], ⟨27, true, (73487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [48, 68, 3, 75, 24, 82], ⟨347, false, (159693/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [49, 69, 4, 76, 84, 30], ⟨137, true, (136451/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [48, 70, 14, 75, 100, 45, 34], ⟨37, true, (8811/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [10, 70, 18, 25, 31, 77, 28], ⟨478, true, (132743/1000000)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (132743/1000000)⟩, ⟨37, true, (8811/50000)⟩, ⟨137, true, (136451/1000000)⟩, ⟨347, false, (159693/250000)⟩, ⟨27, true, (73487/500000)⟩, ⟨36, true, (93923/1000000)⟩, ⟨26, true, (137951/1000000)⟩, ⟨478, true, (65919/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 71, 19, 26, 76, 40, 73], ⟨578, true, (26179/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [50, 43, 20, 73, 11, 97, 96], ⟨67, true, (61221/500000)⟩⟩, ⟨.polynomial 45, [8, 46, 91], ⟨24, true, (374629/1000000)⟩⟩, ⟨.polynomial 46, [8, 47, 17], ⟨34, true, (177407/500000)⟩⟩, ⟨.polynomial 47, [9, 100, 16], ⟨38, true, (61969/200000)⟩⟩, ⟨.polynomial 47, [70, 101, 17], ⟨36, false, (333169/1000000)⟩⟩, ⟨.polynomial 48, [7, 100, 89], ⟨39, true, (18111/50000)⟩⟩, ⟨.polynomial 49, [107, 106, 24], ⟨45, true, (155961/500000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (155961/500000)⟩, ⟨39, true, (18111/50000)⟩, ⟨36, false, (333169/1000000)⟩, ⟨38, true, (61969/200000)⟩, ⟨34, true, (177407/500000)⟩, ⟨24, true, (374629/1000000)⟩, ⟨67, true, (61221/500000)⟩, ⟨578, true, (26179/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [107, 6, 82], ⟨56, true, (154221/500000)⟩⟩, ⟨.polynomial 51, [108, 47, 8], ⟨58, true, (181811/500000)⟩⟩, ⟨.polynomial 52, [8, 104, 81], ⟨69, true, (154221/500000)⟩⟩, ⟨.polynomial 53, [72, 100, 19], ⟨146, false, (587973/1000000)⟩⟩, ⟨.polynomial 54, [101, 51, 35], ⟨249, true, (395621/1000000)⟩⟩, ⟨.polynomial 55, [27, 98, 37], ⟨347, true, (34231/100000)⟩⟩, ⟨.polynomial 56, [28, 98, 37], ⟨349, true, (388533/1000000)⟩⟩, ⟨.polynomial 57, [58, 27, 56], ⟨138, true, (202241/500000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (202241/500000)⟩, ⟨349, true, (388533/1000000)⟩, ⟨347, true, (34231/100000)⟩, ⟨249, true, (395621/1000000)⟩, ⟨146, false, (587973/1000000)⟩, ⟨69, true, (154221/500000)⟩, ⟨58, true, (181811/500000)⟩, ⟨56, true, (154221/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [18, 99, 35], ⟨139, true, (175833/500000)⟩⟩, ⟨.polynomial 59, [102, 29, 37], ⟨378, true, (315283/1000000)⟩⟩, ⟨.polynomial 60, [30, 102, 40], ⟨389, true, (169151/500000)⟩⟩, ⟨.polynomial 61, [98, 19, 91], ⟨148, true, (318743/1000000)⟩⟩, ⟨.polynomial 62, [97, 19, 92], ⟨158, true, (63379/200000)⟩⟩, ⟨.polynomial 63, [47, 40, 92], ⟨169, true, (313629/1000000)⟩⟩, ⟨.polynomial 3, [127, 112, 126, 70, 92], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 64, [128, 107, 16, 116, 17], ⟨239, true, (127069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (127069/1000000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨169, true, (313629/1000000)⟩, ⟨158, true, (63379/200000)⟩, ⟨148, true, (318743/1000000)⟩, ⟨389, true, (169151/500000)⟩, ⟨378, true, (315283/1000000)⟩, ⟨139, true, (175833/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨239, true, (127069/1000000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨169, true, (313629/1000000)⟩, ⟨158, true, (63379/200000)⟩, ⟨148, true, (318743/1000000)⟩, ⟨389, true, (169151/500000)⟩, ⟨378, true, (315283/1000000)⟩, ⟨139, true, (175833/500000)⟩, ⟨138, true, (202241/500000)⟩, ⟨349, true, (388533/1000000)⟩, ⟨347, true, (34231/100000)⟩, ⟨249, true, (395621/1000000)⟩, ⟨146, false, (587973/1000000)⟩, ⟨69, true, (154221/500000)⟩, ⟨58, true, (181811/500000)⟩, ⟨56, true, (154221/500000)⟩, ⟨45, true, (155961/500000)⟩, ⟨39, true, (18111/50000)⟩, ⟨38, true, (61969/200000)⟩, ⟨34, true, (177407/500000)⟩, ⟨24, true, (374629/1000000)⟩, ⟨67, true, (61221/500000)⟩, ⟨578, true, (26179/200000)⟩, ⟨37, true, (8811/50000)⟩, ⟨347, false, (159693/250000)⟩, ⟨27, true, (73487/500000)⟩, ⟨26, true, (137951/1000000)⟩, ⟨126, true, (38823/200000)⟩, ⟨16, true, (123981/1000000)⟩, ⟨368, true, (61461/500000)⟩, ⟨136, false, (192667/500000)⟩, ⟨69, false, (124247/200000)⟩, ⟨378, false, (119211/250000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨467, true, (132097/1000000)⟩, ⟨146, true, (352671/1000000)⟩, ⟨167, true, (49207/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨89, true, (164311/500000)⟩, ⟨149, true, (14293/125000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨389, false, (3417388757/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨135, false, (17447/20000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨14, false, (740881/1000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15773315063/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 27, 28, 30, 32, 34, 36, 37, 39, 42, 45, 48, 49, 50, 51, 52, 55, 58, 70, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 124, 125, 128, 129] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [18, 74, 17, 29, 45], ⟨36, true, (13413/125000)⟩⟩, ⟨.polynomial 6, [2, 77, 83, 78, 48], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 7, [0, 37, 81, 79, 55], ⟨346, true, (58661/500000)⟩⟩, ⟨.polynomial 8, [1, 7, 83, 79, 41], ⟨248, true, (7081/62500)⟩⟩, ⟨.polynomial 66, [75, 45, 74, 8, 41], ⟨489, true, (16453/125000)⟩⟩, ⟨.polynomial 67, [21, 71, 44, 75, 42], ⟨59, true, (125431/1000000)⟩⟩, ⟨.polynomial 68, [77, 72, 76, 9, 43], ⟨589, true, (4983/40000)⟩⟩, ⟨.polynomial 9, [97, 84, 96, 8, 60], ⟨13, true, (108211/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (108211/1000000)⟩, ⟨589, true, (4983/40000)⟩, ⟨59, true, (125431/1000000)⟩, ⟨489, true, (16453/125000)⟩, ⟨248, true, (7081/62500)⟩, ⟨346, true, (58661/500000)⟩, ⟨234, true, (21621/200000)⟩, ⟨36, true, (13413/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [88, 44, 35, 77, 20], ⟨127, true, (146863/1000000)⟩⟩, ⟨.polynomial 11, [86, 75, 16, 81, 58], ⟨149, true, (24971/200000)⟩⟩, ⟨.polynomial 12, [87, 74, 18, 79, 54], ⟨137, true, (8767/62500)⟩⟩, ⟨.polynomial 70, [8, 13, 85, 46, 41], ⟨469, true, (90303/500000)⟩⟩, ⟨.polynomial 71, [22, 6, 85, 28, 21, 99, 70], ⟨479, true, (123893/1000000)⟩⟩, ⟨.polynomial 72, [19, 7, 18, 100, 86, 27, 71], ⟨789, true, (30041/250000)⟩⟩, ⟨.polynomial 13, [91, 98, 18, 13, 90, 42, 61], ⟨46, true, (79909/500000)⟩⟩, ⟨.polynomial 73, [81, 103, 5, 102, 85, 101, 52], ⟨79, true, (3779/40000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (3779/40000)⟩, ⟨46, true, (79909/500000)⟩, ⟨789, true, (30041/250000)⟩, ⟨479, true, (123893/1000000)⟩, ⟨469, true, (90303/500000)⟩, ⟨137, true, (8767/62500)⟩, ⟨149, true, (24971/200000)⟩, ⟨127, true, (146863/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [90, 36, 29, 14, 33, 95, 68], ⟨36, true, (58247/500000)⟩⟩, ⟨.polynomial 74, [32, 13, 101, 98, 31, 96, 79], ⟨568, true, (61/500)⟩⟩, ⟨.polynomial 16, [102, 29, 58, 97, 31, 14, 80], ⟨689, true, (7413/50000)⟩⟩, ⟨.polynomial 75, [55, 17, 94, 99, 8, 98, 52], ⟨136, true, (150249/1000000)⟩⟩, ⟨.polynomial 76, [24, 103, 28, 99, 96, 47, 58], ⟨268, true, (3051/31250)⟩⟩, ⟨.polynomial 19, [90, 26, 85, 30, 25, 94, 67], ⟨478, true, (5637/40000)⟩⟩, ⟨.polynomial 77, [105, 12, 96, 102, 22, 57, 60], ⟨269, true, (27687/200000)⟩⟩, ⟨.polynomial 23, [21, 59, 103, 98, 24, 57, 61], ⟨267, true, (819/8000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (819/8000)⟩, ⟨269, true, (27687/200000)⟩, ⟨478, true, (5637/40000)⟩, ⟨268, true, (3051/31250)⟩, ⟨136, true, (150249/1000000)⟩, ⟨689, true, (7413/50000)⟩, ⟨568, true, (61/500)⟩, ⟨36, true, (58247/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [104, 108, 113, 3, 114, 92, 86], ⟨168, true, (145551/1000000)⟩⟩, ⟨.polynomial 27, [44, 89, 114, 31, 17, 3, 63], ⟨78, true, (155881/1000000)⟩⟩, ⟨.polynomial 29, [52, 11, 105], ⟨24, true, (390769/1000000)⟩⟩, ⟨.polynomial 78, [53, 111, 6], ⟨28, true, (328583/1000000)⟩⟩, ⟨.polynomial 30, [11, 112, 57], ⟨38, true, (5194/15625)⟩⟩, ⟨.polynomial 31, [52, 13, 102], ⟨39, true, (72739/200000)⟩⟩, ⟨.polynomial 32, [118, 14, 17], ⟨49, true, (38921/125000)⟩⟩, ⟨.polynomial 33, [118, 5, 53], ⟨58, true, (5934/15625)⟩⟩]
def state16 : List Endpoint := [⟨58, true, (5934/15625)⟩, ⟨49, true, (38921/125000)⟩, ⟨39, true, (72739/200000)⟩, ⟨38, true, (5194/15625)⟩, ⟨28, true, (328583/1000000)⟩, ⟨24, true, (390769/1000000)⟩, ⟨78, true, (155881/1000000)⟩, ⟨168, true, (145551/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨58, true, (5934/15625)⟩, ⟨49, true, (38921/125000)⟩, ⟨39, true, (72739/200000)⟩, ⟨38, true, (5194/15625)⟩, ⟨28, true, (328583/1000000)⟩, ⟨24, true, (390769/1000000)⟩, ⟨78, true, (155881/1000000)⟩, ⟨168, true, (145551/1000000)⟩, ⟨267, true, (819/8000)⟩, ⟨269, true, (27687/200000)⟩, ⟨478, true, (5637/40000)⟩, ⟨268, true, (3051/31250)⟩, ⟨136, true, (150249/1000000)⟩, ⟨689, true, (7413/50000)⟩, ⟨568, true, (61/500)⟩, ⟨36, true, (58247/500000)⟩, ⟨79, true, (3779/40000)⟩, ⟨46, true, (79909/500000)⟩, ⟨789, true, (30041/250000)⟩, ⟨469, true, (90303/500000)⟩, ⟨137, true, (8767/62500)⟩, ⟨127, true, (146863/1000000)⟩, ⟨13, true, (108211/1000000)⟩, ⟨589, true, (4983/40000)⟩, ⟨489, true, (16453/125000)⟩, ⟨346, true, (58661/500000)⟩, ⟨234, true, (21621/200000)⟩, ⟨169, true, (313629/1000000)⟩, ⟨378, true, (315283/1000000)⟩, ⟨146, false, (587973/1000000)⟩, ⟨45, true, (155961/500000)⟩, ⟨67, true, (61221/500000)⟩, ⟨347, false, (159693/250000)⟩, ⟨27, true, (73487/500000)⟩, ⟨26, true, (137951/1000000)⟩, ⟨126, true, (38823/200000)⟩, ⟨69, false, (124247/200000)⟩, ⟨378, false, (119211/250000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨467, true, (132097/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨135, false, (17447/20000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨14, false, (740881/1000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 29, 30, 34, 38, 44, 48, 53, 56, 57, 58, 59, 63, 64, 65, 66, 69, 70, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 79, [31, 16, 63], ⟨69, true, (309917/1000000)⟩⟩, ⟨.polynomial 34, [7, 17, 19], ⟨89, true, (9263/25000)⟩⟩, ⟨.polynomial 35, [27, 76, 41], ⟨347, true, (342419/1000000)⟩⟩, ⟨.polynomial 36, [28, 76, 22], ⟨349, true, (24433/62500)⟩⟩, ⟨.polynomial 39, [73, 14, 68], ⟨148, true, (13077/40000)⟩⟩, ⟨.polynomial 80, [8, 42], ⟨37, true, (177469/1000000)⟩⟩, ⟨.polynomial 41, [3, 56], ⟨357, true, (92751/500000)⟩⟩, ⟨.polynomial 81, [34, 36], ⟨149, true, (133369/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (133369/1000000)⟩, ⟨357, true, (92751/500000)⟩, ⟨37, true, (177469/1000000)⟩, ⟨148, true, (13077/40000)⟩, ⟨349, true, (24433/62500)⟩, ⟨347, true, (342419/1000000)⟩, ⟨89, true, (9263/25000)⟩, ⟨69, true, (309917/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [34], ⟨123, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 87, 26, 43, 70, 65], ⟨56, false, (589691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 88, 27, 44, 13, 91, 85], ⟨368, true, (125269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 22, 94, 45, 96, 32, 75], ⟨167, true, (50911/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [70, 5, 98, 6, 69, 60], ⟨378, false, (118613/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [70, 2, 96, 28, 43, 90, 84], ⟨456, true, (148813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 3, 97, 29, 102, 90, 9], ⟨146, true, (11233/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 4, 98, 30, 102, 12, 25], ⟨467, true, (145411/1000000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (145411/1000000)⟩, ⟨146, true, (11233/31250)⟩, ⟨456, true, (148813/1000000)⟩, ⟨378, false, (118613/250000)⟩, ⟨167, true, (50911/500000)⟩, ⟨368, true, (125269/1000000)⟩, ⟨56, false, (589691/1000000)⟩, ⟨123, true, (21621/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 5, 99, 31, 17, 12, 40], ⟨469, true, (216549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [72, 86, 102, 104, 100, 85, 24], ⟨678, true, (24899/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 83, 49, 104, 102, 84, 45], ⟨179, true, (25559/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 82, 35, 50, 49, 5, 89], ⟨457, true, (6713/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [56, 83, 36, 51, 20, 34, 43], ⟨578, true, (161097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [74, 6, 56, 99, 80, 75, 105], ⟨69, false, (154839/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 7, 57, 100, 48, 98], ⟨346, true, (1477/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [76, 8, 58, 101, 74, 67], ⟨169, false, (487851/1000000)⟩⟩]
def state19 : List Endpoint := [⟨169, false, (487851/1000000)⟩, ⟨346, true, (1477/12500)⟩, ⟨69, false, (154839/250000)⟩, ⟨578, true, (161097/1000000)⟩, ⟨457, true, (6713/50000)⟩, ⟨179, true, (25559/200000)⟩, ⟨678, true, (24899/250000)⟩, ⟨469, true, (216549/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [62, 8, 32, 102, 113, 112, 109], ⟨16, true, (31357/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 9, 33, 103, 106, 100, 53], ⟨368, true, (25641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [67, 11, 38, 3, 76, 66], ⟨456, false, (366177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [59, 11, 101, 4, 18, 106, 48], ⟨126, true, (8023/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [77, 95, 48, 21, 103, 99, 23], ⟨478, true, (142743/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [16, 11, 3, 103, 119, 62, 33], ⟨26, true, (76881/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [59, 18, 14, 99, 106, 42], ⟨137, true, (35987/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [76, 95, 2, 100, 36, 120, 35], ⟨27, true, (161107/1000000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (161107/1000000)⟩, ⟨137, true, (35987/250000)⟩, ⟨26, true, (76881/500000)⟩, ⟨478, true, (142743/1000000)⟩, ⟨126, true, (8023/40000)⟩, ⟨456, false, (366177/1000000)⟩, ⟨368, true, (25641/200000)⟩, ⟨16, true, (31357/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (161107/1000000)⟩, ⟨137, true, (35987/250000)⟩, ⟨26, true, (76881/500000)⟩, ⟨126, true, (8023/40000)⟩, ⟨456, false, (366177/1000000)⟩, ⟨368, true, (25641/200000)⟩, ⟨16, true, (31357/250000)⟩, ⟨169, false, (487851/1000000)⟩, ⟨346, true, (1477/12500)⟩, ⟨69, false, (154839/250000)⟩, ⟨578, true, (161097/1000000)⟩, ⟨457, true, (6713/50000)⟩, ⟨179, true, (25559/200000)⟩, ⟨678, true, (24899/250000)⟩, ⟨469, true, (216549/1000000)⟩, ⟨467, true, (145411/1000000)⟩, ⟨146, true, (11233/31250)⟩, ⟨167, true, (50911/500000)⟩, ⟨149, true, (133369/1000000)⟩, ⟨148, true, (13077/40000)⟩, ⟨89, true, (9263/25000)⟩, ⟨69, true, (309917/1000000)⟩, ⟨39, true, (72739/200000)⟩, ⟨38, true, (5194/15625)⟩, ⟨78, true, (155881/1000000)⟩, ⟨168, true, (145551/1000000)⟩, ⟨269, true, (27687/200000)⟩, ⟨268, true, (3051/31250)⟩, ⟨136, true, (150249/1000000)⟩, ⟨689, true, (7413/50000)⟩, ⟨36, true, (58247/500000)⟩, ⟨79, true, (3779/40000)⟩, ⟨46, true, (79909/500000)⟩, ⟨789, true, (30041/250000)⟩, ⟨13, true, (108211/1000000)⟩, ⟨489, true, (16453/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 24, 27, 30, 31, 34, 35, 38, 39, 41, 43, 44, 45, 47, 48, 49, 50, 54, 56, 58, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 59, 12, 17, 19, 64, 35], ⟨478, true, (29131/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [42, 34, 13, 61, 35, 24, 23], ⟨37, true, (184343/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [43, 35, 14, 62, 8, 81, 23], ⟨67, true, (127963/1000000)⟩⟩, ⟨.polynomial 45, [5, 35, 77], ⟨24, true, (20329/50000)⟩⟩, ⟨.polynomial 82, [6, 83, 31], ⟨28, true, (172197/500000)⟩⟩, ⟨.polynomial 46, [35, 37, 13], ⟨34, true, (49309/125000)⟩⟩, ⟨.polynomial 47, [59, 85, 11], ⟨36, false, (163943/500000)⟩⟩, ⟨.polynomial 48, [5, 38, 75], ⟨39, true, (185909/500000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (185909/500000)⟩, ⟨36, false, (163943/500000)⟩, ⟨34, true, (49309/125000)⟩, ⟨28, true, (172197/500000)⟩, ⟨24, true, (20329/50000)⟩, ⟨67, true, (127963/1000000)⟩, ⟨37, true, (184343/1000000)⟩, ⟨478, true, (29131/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [91, 90, 19], ⟨45, true, (16013/50000)⟩⟩, ⟨.polynomial 50, [91, 6, 70], ⟨56, true, (313963/1000000)⟩⟩, ⟨.polynomial 51, [92, 34, 20], ⟨58, true, (204989/500000)⟩⟩, ⟨.polynomial 52, [8, 42, 70], ⟨69, true, (157719/500000)⟩⟩, ⟨.polynomial 53, [62, 86, 15], ⟨146, false, (581513/1000000)⟩⟩, ⟨.polynomial 54, [87, 39, 27], ⟨249, true, (27999/62500)⟩⟩, ⟨.polynomial 55, [22, 84, 29], ⟨347, true, (356571/1000000)⟩⟩, ⟨.polynomial 56, [23, 84, 29], ⟨349, true, (427709/1000000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (427709/1000000)⟩, ⟨347, true, (356571/1000000)⟩, ⟨249, true, (27999/62500)⟩, ⟨146, false, (581513/1000000)⟩, ⟨69, true, (157719/500000)⟩, ⟨58, true, (204989/500000)⟩, ⟨56, true, (313963/1000000)⟩, ⟨45, true, (16013/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [44, 21, 41], ⟨138, true, (84801/200000)⟩⟩, ⟨.polynomial 58, [18, 85, 29], ⟨139, true, (364743/1000000)⟩⟩, ⟨.polynomial 59, [88, 23, 31], ⟨378, true, (320801/1000000)⟩⟩, ⟨.polynomial 60, [24, 88, 48], ⟨389, true, (73893/200000)⟩⟩, ⟨.polynomial 61, [85, 19, 80], ⟨148, true, (66331/200000)⟩⟩, ⟨.polynomial 62, [84, 31, 81], ⟨158, true, (347097/1000000)⟩⟩, ⟨.polynomial 63, [39, 34, 81], ⟨169, true, (322617/1000000)⟩⟩, ⟨.polynomial 3, [109, 98, 108, 59, 81], ⟨123, true, (108109/1000000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (108109/1000000)⟩, ⟨169, true, (322617/1000000)⟩, ⟨158, true, (347097/1000000)⟩, ⟨148, true, (66331/200000)⟩, ⟨389, true, (73893/200000)⟩, ⟨378, true, (320801/1000000)⟩, ⟨139, true, (364743/1000000)⟩, ⟨138, true, (84801/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [110, 93, 16, 102, 17], ⟨239, true, (65919/500000)⟩⟩, ⟨.polynomial 6, [1, 96, 102, 97, 70], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 7, [0, 42, 100, 98, 76], ⟨346, true, (59081/500000)⟩⟩, ⟨.polynomial 8, [1, 6, 102, 98, 66], ⟨248, true, (22979/200000)⟩⟩, ⟨.polynomial 66, [95, 46, 94, 7, 66], ⟨489, true, (14133/100000)⟩⟩, ⟨.polynomial 67, [20, 91, 69, 95, 67], ⟨59, true, (25593/200000)⟩⟩, ⟨.polynomial 68, [97, 92, 96, 8, 68], ⟨589, true, (66877/500000)⟩⟩, ⟨.polynomial 9, [116, 103, 115, 7, 81], ⟨13, true, (54111/500000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (54111/500000)⟩, ⟨589, true, (66877/500000)⟩, ⟨59, true, (25593/200000)⟩, ⟨489, true, (14133/100000)⟩, ⟨248, true, (22979/200000)⟩, ⟨346, true, (59081/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨239, true, (65919/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 69, [107, 49, 35, 97, 19], ⟨127, true, (30719/200000)⟩⟩, ⟨.polynomial 83, [105, 50, 61, 98, 20], ⟨137, true, (145547/1000000)⟩⟩, ⟨.polynomial 71, [19, 4, 102, 25, 18, 116, 88], ⟨479, true, (26409/200000)⟩⟩, ⟨.polynomial 72, [16, 5, 15, 117, 103, 24, 89], ⟨789, true, (130153/1000000)⟩⟩, ⟨.polynomial 13, [108, 115, 15, 66, 107, 42, 81], ⟨46, true, (83219/500000)⟩⟩, ⟨.polynomial 73, [99, 120, 55, 119, 103, 118, 75], ⟨79, true, (97063/1000000)⟩⟩, ⟨.polynomial 84, [116, 58, 107, 33, 13, 117, 91], ⟨269, true, (28683/200000)⟩⟩, ⟨.polynomial 14, [108, 35, 27, 13, 31, 113, 88], ⟨36, true, (121779/1000000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (121779/1000000)⟩, ⟨269, true, (28683/200000)⟩, ⟨79, true, (97063/1000000)⟩, ⟨46, true, (83219/500000)⟩, ⟨789, true, (130153/1000000)⟩, ⟨479, true, (26409/200000)⟩, ⟨137, true, (145547/1000000)⟩, ⟨127, true, (30719/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨36, true, (121779/1000000)⟩, ⟨269, true, (28683/200000)⟩, ⟨79, true, (97063/1000000)⟩, ⟨46, true, (83219/500000)⟩, ⟨789, true, (130153/1000000)⟩, ⟨479, true, (26409/200000)⟩, ⟨137, true, (145547/1000000)⟩, ⟨127, true, (30719/200000)⟩, ⟨13, true, (54111/500000)⟩, ⟨589, true, (66877/500000)⟩, ⟨489, true, (14133/100000)⟩, ⟨248, true, (22979/200000)⟩, ⟨346, true, (59081/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨239, true, (65919/500000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨169, true, (322617/1000000)⟩, ⟨148, true, (66331/200000)⟩, ⟨389, true, (73893/200000)⟩, ⟨378, true, (320801/1000000)⟩, ⟨139, true, (364743/1000000)⟩, ⟨138, true, (84801/200000)⟩, ⟨349, true, (427709/1000000)⟩, ⟨249, true, (27999/62500)⟩, ⟨146, false, (581513/1000000)⟩, ⟨69, true, (157719/500000)⟩, ⟨58, true, (204989/500000)⟩, ⟨56, true, (313963/1000000)⟩, ⟨45, true, (16013/50000)⟩, ⟨34, true, (49309/125000)⟩, ⟨67, true, (127963/1000000)⟩, ⟨37, true, (184343/1000000)⟩, ⟨27, true, (161107/1000000)⟩, ⟨26, true, (76881/500000)⟩, ⟨126, true, (8023/40000)⟩, ⟨456, false, (366177/1000000)⟩, ⟨368, true, (25641/200000)⟩, ⟨69, false, (154839/250000)⟩, ⟨578, true, (161097/1000000)⟩, ⟨469, true, (216549/1000000)⟩, ⟨467, true, (145411/1000000)⟩, ⟨167, true, (50911/500000)⟩, ⟨89, true, (9263/25000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34, 37, 38, 40, 42, 43, 44, 45, 49, 50, 54, 55, 57, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [27, 11, 84, 81, 26, 79, 64], ⟨568, true, (64941/500000)⟩⟩, ⟨.polynomial 16, [85, 24, 43, 80, 26, 12, 65], ⟨689, true, (32569/200000)⟩⟩, ⟨.polynomial 17, [18, 15, 76, 82, 22, 81, 57], ⟨136, true, (152481/1000000)⟩⟩, ⟨.polynomial 76, [20, 86, 24, 82, 79, 37, 48], ⟨268, true, (25443/250000)⟩⟩, ⟨.polynomial 19, [74, 22, 70, 26, 21, 77, 54], ⟨478, true, (76073/500000)⟩⟩, ⟨.polynomial 23, [18, 46, 85, 80, 20, 45, 50], ⟨267, true, (2089/20000)⟩⟩, ⟨.polynomial 24, [86, 90, 95, 2, 96, 75, 70], ⟨168, true, (5889/40000)⟩⟩, ⟨.polynomial 27, [36, 73, 96, 26, 15, 2, 52], ⟨78, true, (32651/200000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (32651/200000)⟩, ⟨168, true, (5889/40000)⟩, ⟨267, true, (2089/20000)⟩, ⟨478, true, (76073/500000)⟩, ⟨268, true, (25443/250000)⟩, ⟨136, true, (152481/1000000)⟩, ⟨689, true, (32569/200000)⟩, ⟨568, true, (64941/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [41, 11, 87], ⟨24, true, (1033/2500)⟩⟩, ⟨.polynomial 78, [42, 93, 5], ⟨28, true, (174267/500000)⟩⟩, ⟨.polynomial 30, [10, 94, 46], ⟨38, true, (42873/125000)⟩⟩, ⟨.polynomial 31, [42, 13, 84], ⟨39, true, (187203/500000)⟩⟩, ⟨.polynomial 32, [100, 14, 17], ⟨49, true, (80527/250000)⟩⟩, ⟨.polynomial 33, [100, 5, 51], ⟨58, true, (52169/125000)⟩⟩, ⟨.polynomial 79, [44, 16, 79], ⟨69, true, (159013/500000)⟩⟩, ⟨.polynomial 34, [7, 17, 19], ⟨89, true, (390471/1000000)⟩⟩]
def state27 : List Endpoint := [⟨89, true, (390471/1000000)⟩, ⟨69, true, (159013/500000)⟩, ⟨58, true, (52169/125000)⟩, ⟨49, true, (80527/250000)⟩, ⟨39, true, (187203/500000)⟩, ⟨38, true, (42873/125000)⟩, ⟨28, true, (174267/500000)⟩, ⟨24, true, (1033/2500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [61, 22, 86], ⟨347, false, (635267/1000000)⟩⟩, ⟨.polynomial 35, [29, 92, 57], ⟨347, true, (356573/1000000)⟩⟩, ⟨.polynomial 36, [30, 92, 57], ⟨349, true, (427711/1000000)⟩⟩, ⟨.polynomial 39, [89, 14, 85], ⟨148, true, (169073/500000)⟩⟩, ⟨.polynomial 41, [2, 73], ⟨357, true, (19317/100000)⟩⟩, ⟨.polynomial 81, [37, 45], ⟨149, true, (34807/250000)⟩⟩, ⟨.polynomial 86, [62, 57], ⟨567, true, (93361/1000000)⟩⟩, ⟨.polynomial 43, [36], ⟨123, true, (10811/100000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (10811/100000)⟩, ⟨567, true, (93361/1000000)⟩, ⟨149, true, (34807/250000)⟩, ⟨357, true, (19317/100000)⟩, ⟨148, true, (169073/500000)⟩, ⟨349, true, (427711/1000000)⟩, ⟨347, true, (356573/1000000)⟩, ⟨347, false, (635267/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [88, 103, 27, 57, 87, 82], ⟨56, false, (588853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 21, 109, 58, 114, 105, 5], ⟨146, true, (181497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 22, 110, 59, 112, 33, 92], ⟨167, true, (4117/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 6, 114, 58, 86, 79], ⟨378, false, (473829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [87, 64, 112, 28, 56, 106, 100], ⟨456, true, (15193/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 65, 113, 29, 117, 11, 24], ⟨467, true, (150759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 66, 114, 30, 17, 11, 40], ⟨469, true, (232043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [88, 36, 33, 119, 115, 100, 29], ⟨678, true, (20193/200000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (20193/200000)⟩, ⟨469, true, (232043/1000000)⟩, ⟨467, true, (150759/1000000)⟩, ⟨456, true, (15193/100000)⟩, ⟨378, false, (473829/1000000)⟩, ⟨167, true, (4117/40000)⟩, ⟨146, true, (181497/500000)⟩, ⟨56, false, (588853/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 9, 62, 119, 117, 99, 48], ⟨179, true, (8079/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [70, 98, 35, 63, 61, 4, 104], ⟨457, true, (136359/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [71, 99, 36, 64, 20, 33, 43], ⟨578, true, (173847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [91, 9, 69, 114, 96, 92, 120], ⟨69, false, (618377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [92, 10, 70, 115, 49, 113], ⟨346, true, (118599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [93, 11, 71, 116, 91, 85], ⟨169, false, (487081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [81, 8, 32, 117, 128, 127, 124], ⟨16, true, (25217/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [82, 9, 33, 118, 121, 115, 58], ⟨368, true, (129079/1000000)⟩⟩]
def state30 : List Endpoint := [⟨368, true, (129079/1000000)⟩, ⟨16, true, (25217/200000)⟩, ⟨169, false, (487081/1000000)⟩, ⟨346, true, (118599/1000000)⟩, ⟨69, false, (618377/1000000)⟩, ⟨578, true, (173847/1000000)⟩, ⟨457, true, (136359/1000000)⟩, ⟨179, true, (8079/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨368, true, (129079/1000000)⟩, ⟨16, true, (25217/200000)⟩, ⟨169, false, (487081/1000000)⟩, ⟨346, true, (118599/1000000)⟩, ⟨69, false, (618377/1000000)⟩, ⟨578, true, (173847/1000000)⟩, ⟨457, true, (136359/1000000)⟩, ⟨179, true, (8079/62500)⟩, ⟨678, true, (20193/200000)⟩, ⟨469, true, (232043/1000000)⟩, ⟨467, true, (150759/1000000)⟩, ⟨378, false, (473829/1000000)⟩, ⟨167, true, (4117/40000)⟩, ⟨146, true, (181497/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨567, true, (93361/1000000)⟩, ⟨149, true, (34807/250000)⟩, ⟨148, true, (169073/500000)⟩, ⟨347, false, (635267/1000000)⟩, ⟨89, true, (390471/1000000)⟩, ⟨69, true, (159013/500000)⟩, ⟨39, true, (187203/500000)⟩, ⟨38, true, (42873/125000)⟩, ⟨28, true, (174267/500000)⟩, ⟨24, true, (1033/2500)⟩, ⟨78, true, (32651/200000)⟩, ⟨168, true, (5889/40000)⟩, ⟨478, true, (76073/500000)⟩, ⟨268, true, (25443/250000)⟩, ⟨136, true, (152481/1000000)⟩, ⟨689, true, (32569/200000)⟩, ⟨36, true, (121779/1000000)⟩, ⟨269, true, (28683/200000)⟩, ⟨79, true, (97063/1000000)⟩, ⟨46, true, (83219/500000)⟩, ⟨789, true, (130153/1000000)⟩, ⟨127, true, (30719/200000)⟩, ⟨13, true, (54111/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨239, true, (65919/500000)⟩, ⟨146, false, (581513/1000000)⟩, ⟨27, true, (161107/1000000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 47, 48, 53, 54, 64, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [44, 13, 29, 3, 52, 43], ⟨456, false, (182449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 11, 75, 4, 15, 80, 37], ⟨126, true, (202373/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 10, 2, 76, 92, 43, 25], ⟨26, true, (40427/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [43, 15, 13, 72, 79, 32], ⟨137, true, (7361/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [52, 69, 31, 73, 28, 93, 27], ⟨27, true, (166519/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 69, 12, 17, 19, 87, 44], ⟨237, true, (104091/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 41, 13, 71, 43, 28, 27], ⟨37, true, (9413/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [53, 42, 14, 72, 8, 90, 27], ⟨67, true, (129653/1000000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (129653/1000000)⟩, ⟨37, true, (9413/50000)⟩, ⟨237, true, (104091/1000000)⟩, ⟨27, true, (166519/1000000)⟩, ⟨137, true, (7361/50000)⟩, ⟨26, true, (40427/250000)⟩, ⟨126, true, (202373/1000000)⟩, ⟨456, false, (182449/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [5, 42, 86], ⟨24, true, (210573/500000)⟩⟩, ⟨.polynomial 82, [6, 92, 37], ⟨28, true, (1114/3125)⟩⟩, ⟨.polynomial 46, [41, 44, 13], ⟨34, true, (12713/31250)⟩⟩, ⟨.polynomial 47, [69, 94, 11], ⟨36, false, (81753/250000)⟩⟩, ⟨.polynomial 48, [5, 45, 84], ⟨39, true, (378323/1000000)⟩⟩, ⟨.polynomial 49, [100, 99, 19], ⟨45, true, (322359/1000000)⟩⟩, ⟨.polynomial 50, [100, 6, 29], ⟨56, true, (158007/500000)⟩⟩, ⟨.polynomial 51, [101, 40, 20], ⟨58, true, (215051/500000)⟩⟩]
def state32 : List Endpoint := [⟨58, true, (215051/500000)⟩, ⟨56, true, (158007/500000)⟩, ⟨45, true, (322359/1000000)⟩, ⟨39, true, (378323/1000000)⟩, ⟨36, false, (81753/250000)⟩, ⟨34, true, (12713/31250)⟩, ⟨28, true, (1114/3125)⟩, ⟨24, true, (210573/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [8, 49, 80], ⟨69, true, (79929/250000)⟩⟩, ⟨.polynomial 53, [72, 95, 15], ⟨146, false, (115943/200000)⟩⟩, ⟨.polynomial 54, [96, 50, 27], ⟨249, true, (234229/500000)⟩⟩, ⟨.polynomial 55, [22, 93, 29], ⟨347, true, (181179/500000)⟩⟩, ⟨.polynomial 56, [23, 93, 29], ⟨349, true, (221821/500000)⟩⟩, ⟨.polynomial 57, [50, 21, 47], ⟨138, true, (85757/200000)⟩⟩, ⟨.polynomial 58, [18, 94, 29], ⟨139, true, (92371/250000)⟩⟩, ⟨.polynomial 59, [97, 23, 31], ⟨378, true, (80761/250000)⟩⟩]
def state33 : List Endpoint := [⟨378, true, (80761/250000)⟩, ⟨139, true, (92371/250000)⟩, ⟨138, true, (85757/200000)⟩, ⟨349, true, (221821/500000)⟩, ⟨347, true, (181179/500000)⟩, ⟨249, true, (234229/500000)⟩, ⟨146, false, (115943/200000)⟩, ⟨69, true, (79929/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [24, 97, 54], ⟨389, true, (96231/250000)⟩⟩, ⟨.polynomial 62, [92, 30, 90], ⟨158, true, (359847/1000000)⟩⟩, ⟨.polynomial 63, [38, 33, 90], ⟨169, true, (325189/1000000)⟩⟩, ⟨.polynomial 64, [117, 100, 14, 109, 15], ⟨239, true, (134041/1000000)⟩⟩, ⟨.polynomial 8, [66, 45, 107, 103, 72], ⟨248, true, (57849/500000)⟩⟩, ⟨.polynomial 66, [100, 45, 99, 46, 72], ⟨489, true, (36271/250000)⟩⟩, ⟨.polynomial 67, [16, 96, 75, 100, 73], ⟨59, true, (128603/1000000)⟩⟩, ⟨.polynomial 68, [102, 97, 101, 5, 74], ⟨589, true, (137629/1000000)⟩⟩]
def state34 : List Endpoint := [⟨589, true, (137629/1000000)⟩, ⟨59, true, (128603/1000000)⟩, ⟨489, true, (36271/250000)⟩, ⟨248, true, (57849/500000)⟩, ⟨239, true, (134041/1000000)⟩, ⟨169, true, (325189/1000000)⟩, ⟨158, true, (359847/1000000)⟩, ⟨389, true, (96231/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [121, 108, 120, 46, 87], ⟨13, true, (108223/1000000)⟩⟩, ⟨.polynomial 69, [112, 45, 31, 102, 15], ⟨127, true, (155681/1000000)⟩⟩, ⟨.polynomial 83, [110, 46, 63, 103, 16], ⟨137, true, (147677/1000000)⟩⟩, ⟨.polynomial 71, [15, 4, 107, 21, 14, 121, 94], ⟨479, true, (135081/1000000)⟩⟩, ⟨.polynomial 72, [12, 5, 11, 122, 108, 20, 95], ⟨789, true, (8407/62500)⟩⟩, ⟨.polynomial 13, [113, 120, 54, 68, 112, 38, 87], ⟨46, true, (170213/1000000)⟩⟩, ⟨.polynomial 73, [104, 125, 54, 124, 108, 123, 81], ⟨79, true, (98843/1000000)⟩⟩, ⟨.polynomial 87, [121, 64, 113, 29, 33, 122, 97], ⟨267, true, (105657/1000000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (105657/1000000)⟩, ⟨79, true, (98843/1000000)⟩, ⟨46, true, (170213/1000000)⟩, ⟨789, true, (8407/62500)⟩, ⟨479, true, (135081/1000000)⟩, ⟨137, true, (147677/1000000)⟩, ⟨127, true, (155681/1000000)⟩, ⟨13, true, (108223/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨267, true, (105657/1000000)⟩, ⟨79, true, (98843/1000000)⟩, ⟨46, true, (170213/1000000)⟩, ⟨789, true, (8407/62500)⟩, ⟨479, true, (135081/1000000)⟩, ⟨137, true, (147677/1000000)⟩, ⟨127, true, (155681/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨589, true, (137629/1000000)⟩, ⟨489, true, (36271/250000)⟩, ⟨248, true, (57849/500000)⟩, ⟨239, true, (134041/1000000)⟩, ⟨169, true, (325189/1000000)⟩, ⟨389, true, (96231/250000)⟩, ⟨378, true, (80761/250000)⟩, ⟨139, true, (92371/250000)⟩, ⟨138, true, (85757/200000)⟩, ⟨349, true, (221821/500000)⟩, ⟨347, true, (181179/500000)⟩, ⟨249, true, (234229/500000)⟩, ⟨146, false, (115943/200000)⟩, ⟨69, true, (79929/250000)⟩, ⟨58, true, (215051/500000)⟩, ⟨56, true, (158007/500000)⟩, ⟨45, true, (322359/1000000)⟩, ⟨39, true, (378323/1000000)⟩, ⟨34, true, (12713/31250)⟩, ⟨28, true, (1114/3125)⟩, ⟨24, true, (210573/500000)⟩, ⟨67, true, (129653/1000000)⟩, ⟨37, true, (9413/50000)⟩, ⟨27, true, (166519/1000000)⟩, ⟨26, true, (40427/250000)⟩, ⟨126, true, (202373/1000000)⟩, ⟨456, false, (182449/500000)⟩, ⟨368, true, (129079/1000000)⟩, ⟨69, false, (618377/1000000)⟩, ⟨578, true, (173847/1000000)⟩, ⟨467, true, (150759/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨148, true, (169073/500000)⟩, ⟨89, true, (390471/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 44, 45, 50, 54, 57, 59, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 84, [83, 41, 74, 27, 11, 84, 59], ⟨269, true, (74607/500000)⟩⟩, ⟨.polynomial 14, [75, 29, 22, 43, 26, 80, 56], ⟨36, true, (124549/1000000)⟩⟩, ⟨.polynomial 74, [25, 12, 86, 83, 24, 81, 66], ⟨568, true, (16663/125000)⟩⟩, ⟨.polynomial 16, [87, 22, 44, 82, 24, 13, 67], ⟨689, true, (84689/500000)⟩⟩, ⟨.polynomial 17, [16, 46, 78, 84, 19, 83, 59], ⟨136, true, (153303/1000000)⟩⟩, ⟨.polynomial 76, [45, 88, 21, 84, 81, 38, 50], ⟨268, true, (51581/500000)⟩⟩, ⟨.polynomial 19, [76, 19, 72, 23, 46, 79, 56], ⟨478, true, (39313/250000)⟩⟩, ⟨.polynomial 24, [87, 91, 96, 1, 97, 76, 71], ⟨168, true, (147787/1000000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (147787/1000000)⟩, ⟨478, true, (39313/250000)⟩, ⟨268, true, (51581/500000)⟩, ⟨136, true, (153303/1000000)⟩, ⟨689, true, (84689/500000)⟩, ⟨568, true, (16663/125000)⟩, ⟨36, true, (124549/1000000)⟩, ⟨269, true, (74607/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [34, 74, 97, 22, 15, 1, 53], ⟨78, true, (165917/1000000)⟩⟩, ⟨.polynomial 29, [41, 11, 88], ⟨24, true, (424921/1000000)⟩⟩, ⟨.polynomial 78, [42, 94, 4], ⟨28, true, (35787/100000)⟩⟩, ⟨.polynomial 30, [9, 95, 46], ⟨38, true, (86657/250000)⟩⟩, ⟨.polynomial 31, [42, 13, 85], ⟨39, true, (380103/1000000)⟩⟩, ⟨.polynomial 32, [101, 14, 17], ⟨49, true, (81731/250000)⟩⟩, ⟨.polynomial 33, [101, 5, 51], ⟨58, true, (108191/250000)⟩⟩, ⟨.polynomial 79, [44, 16, 80], ⟨69, true, (40187/125000)⟩⟩]
def state37 : List Endpoint := [⟨69, true, (40187/125000)⟩, ⟨58, true, (108191/250000)⟩, ⟨49, true, (81731/250000)⟩, ⟨39, true, (380103/1000000)⟩, ⟨38, true, (86657/250000)⟩, ⟨28, true, (35787/100000)⟩, ⟨24, true, (424921/1000000)⟩, ⟨78, true, (165917/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [7, 17, 19], ⟨89, true, (49909/125000)⟩⟩, ⟨.polynomial 88, [96, 17, 55], ⟨247, true, (43677/125000)⟩⟩, ⟨.polynomial 85, [63, 23, 88], ⟨347, false, (633137/1000000)⟩⟩, ⟨.polynomial 39, [89, 12, 85], ⟨148, true, (85813/250000)⟩⟩, ⟨.polynomial 41, [38, 73], ⟨357, true, (12269/62500)⟩⟩, ⟨.polynomial 81, [33, 41], ⟨149, true, (14091/100000)⟩⟩, ⟨.polynomial 86, [60, 56], ⟨567, true, (12123/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [87, 102, 25, 55, 86, 81], ⟨56, false, (36777/62500)⟩⟩]
def state38 : List Endpoint := [⟨56, false, (36777/62500)⟩, ⟨567, true, (12123/125000)⟩, ⟨149, true, (14091/100000)⟩, ⟨357, true, (12269/62500)⟩, ⟨148, true, (85813/250000)⟩, ⟨347, false, (633137/1000000)⟩, ⟨247, true, (43677/125000)⟩, ⟨89, true, (49909/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 18, 108, 56, 113, 104, 4], ⟨146, true, (91319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 19, 109, 57, 113, 7, 18], ⟨467, true, (1533/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 20, 110, 58, 112, 32, 92], ⟨167, true, (103267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 6, 114, 57, 86, 79], ⟨378, false, (473473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [87, 63, 112, 26, 52, 106, 100], ⟨456, true, (30557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [88, 64, 113, 27, 15, 46, 38], ⟨469, true, (238397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [87, 34, 31, 118, 114, 99, 26], ⟨678, true, (10171/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 60, 118, 116, 98, 43], ⟨179, true, (4053/31250)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (4053/31250)⟩, ⟨678, true, (10171/100000)⟩, ⟨469, true, (238397/1000000)⟩, ⟨456, true, (30557/200000)⟩, ⟨378, false, (473473/1000000)⟩, ⟨167, true, (103267/1000000)⟩, ⟨467, true, (1533/10000)⟩, ⟨146, true, (91319/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [68, 97, 33, 61, 56, 3, 103], ⟨457, true, (2741/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [69, 98, 34, 62, 18, 30, 41], ⟨578, true, (179247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [90, 9, 67, 113, 95, 91, 119], ⟨69, false, (123549/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [91, 10, 68, 114, 77, 112], ⟨346, true, (118881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [92, 11, 69, 115, 90, 84], ⟨169, false, (243433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [80, 11, 37, 116, 127, 126, 123], ⟨16, true, (126467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [81, 12, 38, 117, 120, 114, 52], ⟨368, true, (64717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [84, 14, 34, 3, 92, 83], ⟨456, false, (91101/250000)⟩⟩]
def state40 : List Endpoint := [⟨456, false, (91101/250000)⟩, ⟨368, true, (64717/500000)⟩, ⟨16, true, (126467/1000000)⟩, ⟨169, false, (243433/500000)⟩, ⟨346, true, (118881/1000000)⟩, ⟨69, false, (123549/200000)⟩, ⟨578, true, (179247/1000000)⟩, ⟨457, true, (2741/20000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨456, false, (91101/250000)⟩, ⟨368, true, (64717/500000)⟩, ⟨16, true, (126467/1000000)⟩, ⟨169, false, (243433/500000)⟩, ⟨346, true, (118881/1000000)⟩, ⟨69, false, (123549/200000)⟩, ⟨578, true, (179247/1000000)⟩, ⟨457, true, (2741/20000)⟩, ⟨179, true, (4053/31250)⟩, ⟨678, true, (10171/100000)⟩, ⟨469, true, (238397/1000000)⟩, ⟨378, false, (473473/1000000)⟩, ⟨167, true, (103267/1000000)⟩, ⟨467, true, (1533/10000)⟩, ⟨567, true, (12123/125000)⟩, ⟨149, true, (14091/100000)⟩, ⟨148, true, (85813/250000)⟩, ⟨347, false, (633137/1000000)⟩, ⟨89, true, (49909/125000)⟩, ⟨69, true, (40187/125000)⟩, ⟨39, true, (380103/1000000)⟩, ⟨38, true, (86657/250000)⟩, ⟨28, true, (35787/100000)⟩, ⟨24, true, (424921/1000000)⟩, ⟨78, true, (165917/1000000)⟩, ⟨168, true, (147787/1000000)⟩, ⟨478, true, (39313/250000)⟩, ⟨268, true, (51581/500000)⟩, ⟨136, true, (153303/1000000)⟩, ⟨689, true, (84689/500000)⟩, ⟨36, true, (124549/1000000)⟩, ⟨269, true, (74607/500000)⟩, ⟨79, true, (98843/1000000)⟩, ⟨46, true, (170213/1000000)⟩, ⟨789, true, (8407/62500)⟩, ⟨127, true, (155681/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨239, true, (134041/1000000)⟩, ⟨146, false, (115943/200000)⟩, ⟨27, true, (166519/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 20, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 46, 47, 51, 60, 71, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [17, 13, 74, 4, 40, 79, 35], ⟨126, true, (101551/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 10, 2, 75, 91, 40, 23], ⟨26, true, (41281/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [40, 14, 15, 71, 78, 30], ⟨137, true, (74109/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [51, 68, 29, 72, 26, 92, 25], ⟨27, true, (21151/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 68, 12, 16, 44, 86, 41], ⟨237, true, (104591/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [51, 39, 13, 70, 41, 26, 25], ⟨37, true, (37973/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [52, 40, 14, 71, 8, 89, 25], ⟨67, true, (65203/500000)⟩⟩, ⟨.polynomial 45, [5, 40, 85], ⟨24, true, (428337/1000000)⟩⟩]
def state41 : List Endpoint := [⟨24, true, (428337/1000000)⟩, ⟨67, true, (65203/500000)⟩, ⟨37, true, (37973/200000)⟩, ⟨237, true, (104591/1000000)⟩, ⟨27, true, (21151/125000)⟩, ⟨137, true, (74109/500000)⟩, ⟨26, true, (41281/250000)⟩, ⟨126, true, (101551/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [6, 91, 35], ⟨28, true, (180643/500000)⟩⟩, ⟨.polynomial 46, [39, 42, 13], ⟨34, true, (413643/1000000)⟩⟩, ⟨.polynomial 47, [68, 93, 11], ⟨36, false, (326657/1000000)⟩⟩, ⟨.polynomial 48, [5, 43, 83], ⟨39, true, (95427/250000)⟩⟩, ⟨.polynomial 49, [99, 98, 19], ⟨45, true, (6461/20000)⟩⟩, ⟨.polynomial 50, [99, 6, 27], ⟨56, true, (32039/100000)⟩⟩, ⟨.polynomial 51, [100, 38, 20], ⟨58, true, (109541/250000)⟩⟩, ⟨.polynomial 52, [8, 47, 79], ⟨69, true, (322249/1000000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (322249/1000000)⟩, ⟨58, true, (109541/250000)⟩, ⟨56, true, (32039/100000)⟩, ⟨45, true, (6461/20000)⟩, ⟨39, true, (95427/250000)⟩, ⟨36, false, (326657/1000000)⟩, ⟨34, true, (413643/1000000)⟩, ⟨28, true, (180643/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [71, 94, 15], ⟨146, false, (289493/500000)⟩⟩, ⟨.polynomial 54, [95, 48, 27], ⟨249, true, (480611/1000000)⟩⟩, ⟨.polynomial 55, [22, 92, 31], ⟨347, true, (365181/1000000)⟩⟩, ⟨.polynomial 56, [23, 92, 29], ⟨349, true, (225139/500000)⟩⟩, ⟨.polynomial 57, [48, 21, 45], ⟨138, true, (107631/250000)⟩⟩, ⟨.polynomial 58, [18, 93, 29], ⟨139, true, (185457/500000)⟩⟩, ⟨.polynomial 59, [96, 23, 31], ⟨378, true, (20259/62500)⟩⟩, ⟨.polynomial 60, [24, 96, 52], ⟨389, true, (97953/250000)⟩⟩]
def state43 : List Endpoint := [⟨389, true, (97953/250000)⟩, ⟨378, true, (20259/62500)⟩, ⟨139, true, (185457/500000)⟩, ⟨138, true, (107631/250000)⟩, ⟨349, true, (225139/500000)⟩, ⟨347, true, (365181/1000000)⟩, ⟨249, true, (480611/1000000)⟩, ⟨146, false, (289493/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [91, 30, 89], ⟨158, true, (365247/1000000)⟩⟩, ⟨.polynomial 63, [37, 33, 89], ⟨169, true, (325963/1000000)⟩⟩, ⟨.polynomial 64, [116, 99, 14, 108, 15], ⟨239, true, (2703/20000)⟩⟩, ⟨.polynomial 8, [68, 43, 106, 102, 71], ⟨248, true, (11633/100000)⟩⟩, ⟨.polynomial 66, [99, 43, 98, 44, 71], ⟨489, true, (147147/1000000)⟩⟩, ⟨.polynomial 67, [16, 95, 74, 99, 72], ⟨59, true, (128813/1000000)⟩⟩, ⟨.polynomial 68, [101, 96, 100, 5, 73], ⟨589, true, (139271/1000000)⟩⟩, ⟨.polynomial 69, [110, 43, 30, 100, 14], ⟨127, true, (39101/250000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (39101/250000)⟩, ⟨589, true, (139271/1000000)⟩, ⟨59, true, (128813/1000000)⟩, ⟨489, true, (147147/1000000)⟩, ⟨248, true, (11633/100000)⟩, ⟨239, true, (2703/20000)⟩, ⟨169, true, (325963/1000000)⟩, ⟨158, true, (365247/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 83, [108, 44, 60, 101, 15], ⟨137, true, (29681/200000)⟩⟩, ⟨.polynomial 71, [14, 3, 105, 20, 13, 119, 92], ⟨479, true, (68183/500000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 120, 106, 19, 93], ⟨789, true, (68173/500000)⟩⟩, ⟨.polynomial 13, [111, 118, 51, 65, 110, 37, 85], ⟨46, true, (172543/1000000)⟩⟩, ⟨.polynomial 73, [102, 123, 51, 122, 106, 121, 79], ⟨79, true, (19871/200000)⟩⟩, ⟨.polynomial 87, [119, 61, 111, 28, 32, 120, 95], ⟨267, true, (107007/1000000)⟩⟩, ⟨.polynomial 84, [120, 56, 111, 29, 11, 121, 96], ⟨269, true, (75853/500000)⟩⟩, ⟨.polynomial 14, [112, 31, 23, 80, 27, 117, 93], ⟨36, true, (125987/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (125987/1000000)⟩, ⟨269, true, (75853/500000)⟩, ⟨267, true, (107007/1000000)⟩, ⟨79, true, (19871/200000)⟩, ⟨46, true, (172543/1000000)⟩, ⟨789, true, (68173/500000)⟩, ⟨479, true, (68183/500000)⟩, ⟨137, true, (29681/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨36, true, (125987/1000000)⟩, ⟨269, true, (75853/500000)⟩, ⟨267, true, (107007/1000000)⟩, ⟨79, true, (19871/200000)⟩, ⟨46, true, (172543/1000000)⟩, ⟨789, true, (68173/500000)⟩, ⟨479, true, (68183/500000)⟩, ⟨137, true, (29681/200000)⟩, ⟨127, true, (39101/250000)⟩, ⟨589, true, (139271/1000000)⟩, ⟨489, true, (147147/1000000)⟩, ⟨248, true, (11633/100000)⟩, ⟨239, true, (2703/20000)⟩, ⟨169, true, (325963/1000000)⟩, ⟨389, true, (97953/250000)⟩, ⟨378, true, (20259/62500)⟩, ⟨139, true, (185457/500000)⟩, ⟨138, true, (107631/250000)⟩, ⟨349, true, (225139/500000)⟩, ⟨347, true, (365181/1000000)⟩, ⟨249, true, (480611/1000000)⟩, ⟨146, false, (289493/500000)⟩, ⟨69, true, (322249/1000000)⟩, ⟨58, true, (109541/250000)⟩, ⟨56, true, (32039/100000)⟩, ⟨45, true, (6461/20000)⟩, ⟨34, true, (413643/1000000)⟩, ⟨67, true, (65203/500000)⟩, ⟨37, true, (37973/200000)⟩, ⟨27, true, (21151/125000)⟩, ⟨26, true, (41281/250000)⟩, ⟨126, true, (101551/500000)⟩, ⟨456, false, (91101/250000)⟩, ⟨368, true, (64717/500000)⟩, ⟨69, false, (123549/200000)⟩, ⟨578, true, (179247/1000000)⟩, ⟨467, true, (1533/10000)⟩, ⟨148, true, (85813/250000)⟩, ⟨89, true, (49909/125000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 36, 38, 39, 40, 41, 45, 46, 53, 56, 58, 76, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 74, [24, 11, 83, 80, 23, 78, 63], ⟨568, true, (67709/500000)⟩⟩, ⟨.polynomial 16, [84, 21, 39, 79, 23, 12, 64], ⟨689, true, (86461/500000)⟩⟩, ⟨.polynomial 17, [15, 43, 75, 81, 18, 80, 56], ⟨136, true, (153551/1000000)⟩⟩, ⟨.polynomial 76, [40, 85, 20, 81, 78, 34, 47], ⟨268, true, (103969/1000000)⟩⟩, ⟨.polynomial 19, [73, 18, 69, 22, 41, 76, 53], ⟨478, true, (159763/1000000)⟩⟩, ⟨.polynomial 24, [84, 88, 93, 1, 94, 73, 68], ⟨168, true, (148113/1000000)⟩⟩, ⟨.polynomial 27, [32, 71, 94, 21, 45, 1, 50], ⟨78, true, (83653/500000)⟩⟩, ⟨.polynomial 29, [37, 11, 85], ⟨24, true, (430667/1000000)⟩⟩]
def state46 : List Endpoint := [⟨24, true, (430667/1000000)⟩, ⟨78, true, (83653/500000)⟩, ⟨168, true, (148113/1000000)⟩, ⟨478, true, (159763/1000000)⟩, ⟨268, true, (103969/1000000)⟩, ⟨136, true, (153551/1000000)⟩, ⟨689, true, (86461/500000)⟩, ⟨568, true, (67709/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 78, [38, 91, 4], ⟨28, true, (362093/1000000)⟩⟩, ⟨.polynomial 30, [9, 92, 42], ⟨38, true, (348421/1000000)⟩⟩, ⟨.polynomial 31, [38, 13, 82], ⟨39, true, (19111/50000)⟩⟩, ⟨.polynomial 32, [98, 14, 17], ⟨49, true, (328721/1000000)⟩⟩, ⟨.polynomial 33, [98, 5, 47], ⟨58, true, (439553/1000000)⟩⟩, ⟨.polynomial 79, [40, 16, 77], ⟨69, true, (322761/1000000)⟩⟩, ⟨.polynomial 34, [7, 17, 19], ⟨89, true, (403007/1000000)⟩⟩, ⟨.polynomial 88, [93, 17, 51], ⟨247, true, (353307/1000000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (353307/1000000)⟩, ⟨89, true, (403007/1000000)⟩, ⟨69, true, (322761/1000000)⟩, ⟨58, true, (439553/1000000)⟩, ⟨49, true, (328721/1000000)⟩, ⟨39, true, (19111/50000)⟩, ⟨38, true, (348421/1000000)⟩, ⟨28, true, (362093/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 85, [60, 23, 85], ⟨347, false, (632409/1000000)⟩⟩, ⟨.polynomial 39, [86, 12, 82], ⟨148, true, (345763/1000000)⟩⟩, ⟨.polynomial 41, [37, 70], ⟨357, true, (197833/1000000)⟩⟩, ⟨.polynomial 81, [32, 40], ⟨149, true, (70739/500000)⟩⟩, ⟨.polynomial 86, [56, 52], ⟨567, true, (24673/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [84, 99, 25, 51, 83, 78], ⟨56, false, (588251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 18, 105, 52, 110, 101, 4], ⟨146, true, (366393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 19, 106, 53, 110, 7, 18], ⟨467, true, (31011/200000)⟩⟩]
def state48 : List Endpoint := [⟨467, true, (31011/200000)⟩, ⟨146, true, (366393/1000000)⟩, ⟨56, false, (588251/1000000)⟩, ⟨567, true, (24673/250000)⟩, ⟨149, true, (70739/500000)⟩, ⟨357, true, (197833/1000000)⟩, ⟨148, true, (345763/1000000)⟩, ⟨347, false, (632409/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 20, 107, 54, 109, 32, 89], ⟨167, true, (20677/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [84, 6, 111, 53, 83, 76], ⟨378, false, (29583/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [84, 59, 109, 26, 51, 103, 97], ⟨456, true, (153097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 60, 110, 27, 15, 45, 37], ⟨469, true, (241289/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [84, 34, 31, 115, 111, 96, 26], ⟨678, true, (51057/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 56, 115, 113, 95, 42], ⟨179, true, (12983/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [64, 94, 33, 57, 55, 3, 100], ⟨457, true, (137299/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [65, 95, 34, 58, 18, 30, 40], ⟨578, true, (91009/500000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (91009/500000)⟩, ⟨457, true, (137299/1000000)⟩, ⟨179, true, (12983/100000)⟩, ⟨678, true, (51057/500000)⟩, ⟨469, true, (241289/1000000)⟩, ⟨456, true, (153097/1000000)⟩, ⟨378, false, (29583/62500)⟩, ⟨167, true, (20677/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨578, true, (91009/500000)⟩, ⟨457, true, (137299/1000000)⟩, ⟨179, true, (12983/100000)⟩, ⟨678, true, (51057/500000)⟩, ⟨469, true, (241289/1000000)⟩, ⟨378, false, (29583/62500)⟩, ⟨167, true, (20677/200000)⟩, ⟨467, true, (31011/200000)⟩, ⟨146, true, (366393/1000000)⟩, ⟨567, true, (24673/250000)⟩, ⟨149, true, (70739/500000)⟩, ⟨148, true, (345763/1000000)⟩, ⟨347, false, (632409/1000000)⟩, ⟨89, true, (403007/1000000)⟩, ⟨69, true, (322761/1000000)⟩, ⟨39, true, (19111/50000)⟩, ⟨38, true, (348421/1000000)⟩, ⟨28, true, (362093/1000000)⟩, ⟨24, true, (430667/1000000)⟩, ⟨78, true, (83653/500000)⟩, ⟨168, true, (148113/1000000)⟩, ⟨478, true, (159763/1000000)⟩, ⟨268, true, (103969/1000000)⟩, ⟨136, true, (153551/1000000)⟩, ⟨689, true, (86461/500000)⟩, ⟨36, true, (125987/1000000)⟩, ⟨269, true, (75853/500000)⟩, ⟨267, true, (107007/1000000)⟩, ⟨79, true, (19871/200000)⟩, ⟨46, true, (172543/1000000)⟩, ⟨789, true, (68173/500000)⟩, ⟨127, true, (39101/250000)⟩, ⟨239, true, (2703/20000)⟩, ⟨378, true, (20259/62500)⟩, ⟨146, false, (289493/500000)⟩, ⟨27, true, (21151/125000)⟩, ⟨126, true, (101551/500000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 40, 44, 47, 53, 61, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [53, 8, 36, 76, 58, 54, 82], ⟨69, false, (123487/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 9, 37, 77, 40, 75], ⟨346, true, (119019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [55, 10, 38, 78, 53, 47], ⟨169, false, (24339/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [43, 10, 30, 79, 90, 89, 86], ⟨16, true, (25379/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 11, 31, 80, 83, 77, 37], ⟨368, true, (16201/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [47, 13, 28, 3, 55, 46], ⟨456, false, (72849/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 13, 78, 4, 44, 83, 37], ⟨126, true, (203357/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 10, 2, 79, 95, 42, 24], ⟨26, true, (166739/1000000)⟩⟩]
def state50 : List Endpoint := [⟨26, true, (166739/1000000)⟩, ⟨126, true, (203357/1000000)⟩, ⟨456, false, (72849/200000)⟩, ⟨368, true, (16201/125000)⟩, ⟨16, true, (25379/200000)⟩, ⟨169, false, (24339/50000)⟩, ⟨346, true, (119019/1000000)⟩, ⟨69, false, (123487/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [42, 14, 15, 75, 82, 31], ⟨137, true, (74293/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [55, 72, 30, 76, 27, 96, 26], ⟨27, true, (170481/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 72, 12, 16, 48, 90, 42], ⟨237, true, (52419/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [55, 41, 13, 74, 48, 27, 26], ⟨37, true, (38107/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [56, 42, 14, 75, 8, 93, 26], ⟨67, true, (130751/1000000)⟩⟩, ⟨.polynomial 45, [5, 42, 89], ⟨24, true, (216141/500000)⟩⟩, ⟨.polynomial 82, [6, 95, 36], ⟨28, true, (90927/250000)⟩⟩, ⟨.polynomial 46, [40, 44, 13], ⟨34, true, (417549/1000000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (417549/1000000)⟩, ⟨28, true, (90927/250000)⟩, ⟨24, true, (216141/500000)⟩, ⟨67, true, (130751/1000000)⟩, ⟨37, true, (38107/200000)⟩, ⟨237, true, (52419/500000)⟩, ⟨27, true, (170481/1000000)⟩, ⟨137, true, (74293/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 47, [72, 97, 11], ⟨36, false, (326483/1000000)⟩⟩, ⟨.polynomial 48, [5, 45, 87], ⟨39, true, (38289/100000)⟩⟩, ⟨.polynomial 49, [103, 102, 19], ⟨45, true, (323299/1000000)⟩⟩, ⟨.polynomial 50, [103, 6, 28], ⟨56, true, (322443/1000000)⟩⟩, ⟨.polynomial 51, [104, 39, 20], ⟨58, true, (110581/250000)⟩⟩, ⟨.polynomial 52, [8, 49, 83], ⟨69, true, (161553/500000)⟩⟩, ⟨.polynomial 53, [75, 98, 15], ⟨146, false, (578731/1000000)⟩⟩, ⟨.polynomial 54, [99, 49, 27], ⟨249, true, (97199/200000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (97199/200000)⟩, ⟨146, false, (578731/1000000)⟩, ⟨69, true, (161553/500000)⟩, ⟨58, true, (110581/250000)⟩, ⟨56, true, (322443/1000000)⟩, ⟨45, true, (323299/1000000)⟩, ⟨39, true, (38289/100000)⟩, ⟨36, false, (326483/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 55, [22, 96, 31], ⟨347, true, (183537/500000)⟩⟩, ⟨.polynomial 56, [23, 96, 29], ⟨349, true, (113327/250000)⟩⟩, ⟨.polynomial 57, [49, 21, 46], ⟨138, true, (53909/125000)⟩⟩, ⟨.polynomial 58, [18, 97, 29], ⟨139, true, (46427/125000)⟩⟩, ⟨.polynomial 59, [100, 23, 31], ⟨378, true, (162361/500000)⟩⟩, ⟨.polynomial 60, [24, 100, 53], ⟨389, true, (39553/100000)⟩⟩, ⟨.polynomial 62, [95, 30, 93], ⟨158, true, (184009/500000)⟩⟩, ⟨.polynomial 63, [37, 33, 93], ⟨169, true, (65243/200000)⟩⟩]
def state53 : List Endpoint := [⟨169, true, (65243/200000)⟩, ⟨158, true, (184009/500000)⟩, ⟨389, true, (39553/100000)⟩, ⟨378, true, (162361/500000)⟩, ⟨139, true, (46427/125000)⟩, ⟨138, true, (53909/125000)⟩, ⟨349, true, (113327/250000)⟩, ⟨347, true, (183537/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [120, 103, 14, 112, 15], ⟨239, true, (135559/1000000)⟩⟩, ⟨.polynomial 8, [72, 44, 110, 106, 75], ⟨248, true, (729/6250)⟩⟩, ⟨.polynomial 66, [103, 44, 102, 45, 75], ⟨489, true, (148083/1000000)⟩⟩, ⟨.polynomial 67, [16, 99, 78, 103, 76], ⟨59, true, (128889/1000000)⟩⟩, ⟨.polynomial 68, [105, 100, 104, 5, 77], ⟨589, true, (140113/1000000)⟩⟩, ⟨.polynomial 69, [114, 43, 30, 104, 14], ⟨127, true, (31331/200000)⟩⟩, ⟨.polynomial 83, [112, 44, 61, 105, 15], ⟨137, true, (148651/1000000)⟩⟩, ⟨.polynomial 71, [14, 3, 109, 20, 13, 123, 96], ⟨479, true, (137027/1000000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (137027/1000000)⟩, ⟨137, true, (148651/1000000)⟩, ⟨127, true, (31331/200000)⟩, ⟨589, true, (140113/1000000)⟩, ⟨59, true, (128889/1000000)⟩, ⟨489, true, (148083/1000000)⟩, ⟨248, true, (729/6250)⟩, ⟨239, true, (135559/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨479, true, (137027/1000000)⟩, ⟨137, true, (148651/1000000)⟩, ⟨127, true, (31331/200000)⟩, ⟨589, true, (140113/1000000)⟩, ⟨59, true, (128889/1000000)⟩, ⟨489, true, (148083/1000000)⟩, ⟨248, true, (729/6250)⟩, ⟨239, true, (135559/1000000)⟩, ⟨169, true, (65243/200000)⟩, ⟨389, true, (39553/100000)⟩, ⟨378, true, (162361/500000)⟩, ⟨139, true, (46427/125000)⟩, ⟨138, true, (53909/125000)⟩, ⟨349, true, (113327/250000)⟩, ⟨347, true, (183537/500000)⟩, ⟨249, true, (97199/200000)⟩, ⟨146, false, (578731/1000000)⟩, ⟨69, true, (161553/500000)⟩, ⟨58, true, (110581/250000)⟩, ⟨56, true, (322443/1000000)⟩, ⟨45, true, (323299/1000000)⟩, ⟨39, true, (38289/100000)⟩, ⟨34, true, (417549/1000000)⟩, ⟨28, true, (90927/250000)⟩, ⟨24, true, (216141/500000)⟩, ⟨67, true, (130751/1000000)⟩, ⟨37, true, (38107/200000)⟩, ⟨237, true, (52419/500000)⟩, ⟨27, true, (170481/1000000)⟩, ⟨26, true, (166739/1000000)⟩, ⟨126, true, (203357/1000000)⟩, ⟨456, false, (72849/200000)⟩, ⟨368, true, (16201/125000)⟩, ⟨16, true, (25379/200000)⟩, ⟨69, false, (123487/200000)⟩, ⟨578, true, (91009/500000)⟩, ⟨467, true, (31011/200000)⟩, ⟨149, true, (70739/500000)⟩, ⟨148, true, (345763/1000000)⟩, ⟨89, true, (403007/1000000)⟩, ⟨78, true, (83653/500000)⟩, ⟨36, true, (125987/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 39, 40, 47, 50, 51, 53, 59, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 72, [10, 4, 9, 89, 75, 18, 62], ⟨789, true, (137299/1000000)⟩⟩, ⟨.polynomial 13, [80, 87, 39, 42, 79, 34, 54], ⟨46, true, (6951/40000)⟩⟩, ⟨.polynomial 73, [71, 92, 39, 91, 75, 90, 48], ⟨79, true, (99527/1000000)⟩⟩, ⟨.polynomial 87, [88, 43, 80, 26, 30, 89, 64], ⟨267, true, (53847/500000)⟩⟩, ⟨.polynomial 84, [89, 43, 80, 27, 11, 90, 65], ⟨269, true, (76409/500000)⟩⟩, ⟨.polynomial 14, [81, 29, 22, 49, 26, 86, 62], ⟨36, true, (63319/500000)⟩⟩, ⟨.polynomial 74, [25, 12, 92, 89, 24, 87, 72], ⟨568, true, (13647/100000)⟩⟩, ⟨.polynomial 16, [93, 22, 46, 88, 24, 13, 73], ⟨689, true, (4361/25000)⟩⟩]
def state55 : List Endpoint := [⟨689, true, (4361/25000)⟩, ⟨568, true, (13647/100000)⟩, ⟨36, true, (63319/500000)⟩, ⟨269, true, (76409/500000)⟩, ⟨267, true, (53847/500000)⟩, ⟨79, true, (99527/1000000)⟩, ⟨46, true, (6951/40000)⟩, ⟨789, true, (137299/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 17, [16, 52, 84, 90, 19, 89, 65], ⟨136, true, (38409/250000)⟩⟩, ⟨.polynomial 76, [47, 94, 21, 90, 87, 39, 56], ⟨268, true, (104343/1000000)⟩⟩, ⟨.polynomial 19, [82, 19, 78, 23, 48, 85, 62], ⟨478, true, (161011/1000000)⟩⟩, ⟨.polynomial 24, [93, 97, 102, 1, 103, 82, 77], ⟨168, true, (18533/125000)⟩⟩, ⟨.polynomial 27, [34, 80, 103, 22, 54, 1, 59], ⟨78, true, (168061/1000000)⟩⟩, ⟨.polynomial 29, [42, 11, 94], ⟨24, true, (216757/500000)⟩⟩, ⟨.polynomial 78, [43, 100, 4], ⟨28, true, (182041/500000)⟩⟩, ⟨.polynomial 30, [9, 101, 47], ⟨38, true, (174623/500000)⟩⟩]
def state56 : List Endpoint := [⟨38, true, (174623/500000)⟩, ⟨28, true, (182041/500000)⟩, ⟨24, true, (216757/500000)⟩, ⟨78, true, (168061/1000000)⟩, ⟨168, true, (18533/125000)⟩, ⟨478, true, (161011/1000000)⟩, ⟨268, true, (104343/1000000)⟩, ⟨136, true, (38409/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 31, [42, 13, 91], ⟨39, true, (191531/500000)⟩⟩, ⟨.polynomial 32, [107, 14, 17], ⟨49, true, (164777/500000)⟩⟩, ⟨.polynomial 33, [107, 5, 53], ⟨58, true, (443079/1000000)⟩⟩, ⟨.polynomial 79, [44, 16, 86], ⟨69, true, (161639/500000)⟩⟩, ⟨.polynomial 34, [7, 17, 19], ⟨89, true, (404887/1000000)⟩⟩, ⟨.polynomial 88, [102, 17, 57], ⟨247, true, (355749/1000000)⟩⟩, ⟨.polynomial 85, [69, 23, 94], ⟨347, false, (632163/1000000)⟩⟩, ⟨.polynomial 39, [95, 12, 91], ⟨148, true, (347011/1000000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (347011/1000000)⟩, ⟨347, false, (632163/1000000)⟩, ⟨247, true, (355749/1000000)⟩, ⟨89, true, (404887/1000000)⟩, ⟨69, true, (161639/500000)⟩, ⟨58, true, (443079/1000000)⟩, ⟨49, true, (164777/500000)⟩, ⟨39, true, (191531/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 41, [38, 79], ⟨357, true, (198859/1000000)⟩⟩, ⟨.polynomial 81, [33, 41], ⟨149, true, (35417/250000)⟩⟩, ⟨.polynomial 86, [62, 57], ⟨567, true, (49923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [93, 108, 25, 56, 92, 87], ⟨56, false, (294083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 18, 114, 57, 119, 110, 4], ⟨146, true, (7339/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 19, 115, 58, 119, 7, 18], ⟨467, true, (156011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [94, 20, 116, 59, 118, 32, 98], ⟨167, true, (51713/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [93, 6, 120, 57, 92, 85], ⟨378, false, (473267/1000000)⟩⟩]
def state58 : List Endpoint := [⟨378, false, (473267/1000000)⟩, ⟨167, true, (51713/500000)⟩, ⟨467, true, (156011/1000000)⟩, ⟨146, true, (7339/20000)⟩, ⟨56, false, (294083/500000)⟩, ⟨567, true, (49923/500000)⟩, ⟨149, true, (35417/250000)⟩, ⟨357, true, (198859/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [93, 64, 118, 26, 52, 112, 106], ⟨456, true, (38307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [94, 65, 119, 27, 15, 46, 38], ⟨469, true, (242613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [93, 34, 31, 124, 120, 105, 26], ⟨678, true, (6393/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 60, 124, 122, 104, 43], ⟨179, true, (1039/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [70, 103, 33, 61, 56, 3, 109], ⟨457, true, (34349/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [71, 104, 34, 62, 18, 30, 40], ⟨578, true, (183423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [96, 9, 68, 119, 101, 97, 125], ⟨69, false, (617281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [97, 10, 69, 120, 83, 118], ⟨346, true, (7443/62500)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (7443/62500)⟩, ⟨69, false, (617281/1000000)⟩, ⟨578, true, (183423/1000000)⟩, ⟨457, true, (34349/250000)⟩, ⟨179, true, (1039/8000)⟩, ⟨678, true, (6393/62500)⟩, ⟨469, true, (242613/1000000)⟩, ⟨456, true, (38307/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨346, true, (7443/62500)⟩, ⟨69, false, (617281/1000000)⟩, ⟨578, true, (183423/1000000)⟩, ⟨457, true, (34349/250000)⟩, ⟨179, true, (1039/8000)⟩, ⟨678, true, (6393/62500)⟩, ⟨469, true, (242613/1000000)⟩, ⟨378, false, (473267/1000000)⟩, ⟨167, true, (51713/500000)⟩, ⟨467, true, (156011/1000000)⟩, ⟨146, true, (7339/20000)⟩, ⟨567, true, (49923/500000)⟩, ⟨149, true, (35417/250000)⟩, ⟨148, true, (347011/1000000)⟩, ⟨347, false, (632163/1000000)⟩, ⟨89, true, (404887/1000000)⟩, ⟨69, true, (161639/500000)⟩, ⟨39, true, (191531/500000)⟩, ⟨38, true, (174623/500000)⟩, ⟨28, true, (182041/500000)⟩, ⟨24, true, (216757/500000)⟩, ⟨78, true, (168061/1000000)⟩, ⟨168, true, (18533/125000)⟩, ⟨478, true, (161011/1000000)⟩, ⟨268, true, (104343/1000000)⟩, ⟨136, true, (38409/250000)⟩, ⟨689, true, (4361/25000)⟩, ⟨36, true, (63319/500000)⟩, ⟨269, true, (76409/500000)⟩, ⟨267, true, (53847/500000)⟩, ⟨79, true, (99527/1000000)⟩, ⟨46, true, (6951/40000)⟩, ⟨789, true, (137299/1000000)⟩, ⟨127, true, (31331/200000)⟩, ⟨239, true, (135559/1000000)⟩, ⟨378, true, (162361/500000)⟩, ⟨146, false, (578731/1000000)⟩, ⟨27, true, (170481/1000000)⟩, ⟨126, true, (203357/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 47, 50, 56, 68, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [55, 10, 38, 78, 53, 47], ⟨169, false, (486749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [43, 10, 30, 79, 90, 89, 86], ⟨16, true, (127113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 11, 31, 80, 83, 77, 37], ⟨368, true, (1297/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [47, 13, 28, 3, 55, 46], ⟨456, false, (364187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 13, 78, 4, 44, 83, 37], ⟨126, true, (203447/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 10, 2, 79, 95, 42, 24], ⟨26, true, (167503/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [42, 14, 15, 75, 82, 31], ⟨137, true, (74357/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [55, 72, 30, 76, 27, 96, 26], ⟨27, true, (85549/500000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (85549/500000)⟩, ⟨137, true, (74357/500000)⟩, ⟨26, true, (167503/1000000)⟩, ⟨126, true, (203447/1000000)⟩, ⟨456, false, (364187/1000000)⟩, ⟨368, true, (1297/10000)⟩, ⟨16, true, (127113/1000000)⟩, ⟨169, false, (486749/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 72, 12, 16, 48, 90, 42], ⟨237, true, (10493/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [55, 41, 13, 74, 48, 27, 26], ⟨37, true, (9541/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [56, 42, 14, 75, 8, 93, 26], ⟨67, true, (130911/1000000)⟩⟩, ⟨.polynomial 45, [5, 42, 89], ⟨24, true, (217139/500000)⟩⟩, ⟨.polynomial 82, [6, 95, 36], ⟨28, true, (182423/500000)⟩⟩, ⟨.polynomial 46, [40, 44, 13], ⟨34, true, (419501/1000000)⟩⟩, ⟨.polynomial 47, [72, 97, 11], ⟨36, false, (326391/1000000)⟩⟩, ⟨.polynomial 48, [5, 45, 87], ⟨39, true, (383347/1000000)⟩⟩]
def state61 : List Endpoint := [⟨39, true, (383347/1000000)⟩, ⟨36, false, (326391/1000000)⟩, ⟨34, true, (419501/1000000)⟩, ⟨28, true, (182423/500000)⟩, ⟨24, true, (217139/500000)⟩, ⟨67, true, (130911/1000000)⟩, ⟨37, true, (9541/50000)⟩, ⟨237, true, (10493/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 49, [103, 102, 19], ⟨45, true, (80849/250000)⟩⟩, ⟨.polynomial 50, [103, 6, 28], ⟨56, true, (323757/1000000)⟩⟩, ⟨.polynomial 51, [104, 39, 20], ⟨58, true, (111121/250000)⟩⟩, ⟨.polynomial 52, [8, 49, 83], ⟨69, true, (161719/500000)⟩⟩, ⟨.polynomial 53, [75, 98, 15], ⟨146, false, (578641/1000000)⟩⟩, ⟨.polynomial 54, [99, 49, 27], ⟨249, true, (488431/1000000)⟩⟩, ⟨.polynomial 55, [22, 96, 31], ⟨347, true, (368099/1000000)⟩⟩, ⟨.polynomial 56, [23, 96, 29], ⟨349, true, (454701/1000000)⟩⟩]
def state62 : List Endpoint := [⟨349, true, (454701/1000000)⟩, ⟨347, true, (368099/1000000)⟩, ⟨249, true, (488431/1000000)⟩, ⟨146, false, (578641/1000000)⟩, ⟨69, true, (161719/500000)⟩, ⟨58, true, (111121/250000)⟩, ⟨56, true, (323757/1000000)⟩, ⟨45, true, (80849/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 57, [49, 21, 46], ⟨138, true, (1079/2500)⟩⟩, ⟨.polynomial 58, [18, 97, 29], ⟨139, true, (371589/1000000)⟩⟩, ⟨.polynomial 59, [100, 23, 31], ⟨378, true, (81247/250000)⟩⟩, ⟨.polynomial 60, [24, 100, 53], ⟨389, true, (19857/50000)⟩⟩, ⟨.polynomial 62, [95, 30, 93], ⟨158, true, (369423/1000000)⟩⟩, ⟨.polynomial 63, [37, 33, 93], ⟨169, true, (326301/1000000)⟩⟩, ⟨.polynomial 64, [120, 103, 14, 112, 15], ⟨239, true, (135727/1000000)⟩⟩, ⟨.polynomial 8, [72, 44, 110, 106, 75], ⟨248, true, (23359/200000)⟩⟩]
def state63 : List Endpoint := [⟨248, true, (23359/200000)⟩, ⟨239, true, (135727/1000000)⟩, ⟨169, true, (326301/1000000)⟩, ⟨158, true, (369423/1000000)⟩, ⟨389, true, (19857/50000)⟩, ⟨378, true, (81247/250000)⟩, ⟨139, true, (371589/1000000)⟩, ⟨138, true, (1079/2500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨248, true, (23359/200000)⟩, ⟨239, true, (135727/1000000)⟩, ⟨169, true, (326301/1000000)⟩, ⟨158, true, (369423/1000000)⟩, ⟨389, true, (19857/50000)⟩, ⟨378, true, (81247/250000)⟩, ⟨139, true, (371589/1000000)⟩, ⟨138, true, (1079/2500)⟩, ⟨349, true, (454701/1000000)⟩, ⟨347, true, (368099/1000000)⟩, ⟨249, true, (488431/1000000)⟩, ⟨146, false, (578641/1000000)⟩, ⟨69, true, (161719/500000)⟩, ⟨58, true, (111121/250000)⟩, ⟨56, true, (323757/1000000)⟩, ⟨45, true, (80849/250000)⟩, ⟨39, true, (383347/1000000)⟩, ⟨34, true, (419501/1000000)⟩, ⟨28, true, (182423/500000)⟩, ⟨24, true, (217139/500000)⟩, ⟨67, true, (130911/1000000)⟩, ⟨37, true, (9541/50000)⟩, ⟨237, true, (10493/100000)⟩, ⟨27, true, (85549/500000)⟩, ⟨26, true, (167503/1000000)⟩, ⟨126, true, (203447/1000000)⟩, ⟨456, false, (364187/1000000)⟩, ⟨368, true, (1297/10000)⟩, ⟨16, true, (127113/1000000)⟩, ⟨69, false, (617281/1000000)⟩, ⟨578, true, (183423/1000000)⟩, ⟨167, true, (51713/500000)⟩, ⟨467, true, (156011/1000000)⟩, ⟨149, true, (35417/250000)⟩, ⟨148, true, (347011/1000000)⟩, ⟨89, true, (404887/1000000)⟩, ⟨78, true, (168061/1000000)⟩, ⟨136, true, (38409/250000)⟩, ⟨36, true, (63319/500000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 34, 40, 41, 44, 45, 47, 53, 57, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 66, [71, 33, 70, 34, 43], ⟨489, true, (3713/25000)⟩⟩, ⟨.polynomial 67, [16, 67, 46, 71, 44], ⟨59, true, (64459/500000)⟩⟩, ⟨.polynomial 68, [73, 68, 72, 5, 45], ⟨589, true, (7027/50000)⟩⟩, ⟨.polynomial 69, [82, 34, 28, 72, 14], ⟨127, true, (156743/1000000)⟩⟩, ⟨.polynomial 83, [80, 35, 41, 73, 15], ⟨137, true, (148737/1000000)⟩⟩, ⟨.polynomial 71, [14, 3, 77, 20, 13, 91, 64], ⟨479, true, (2747/20000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 92, 78, 19, 65], ⟨789, true, (137751/1000000)⟩⟩, ⟨.polynomial 13, [83, 90, 41, 45, 82, 35, 57], ⟨46, true, (174359/1000000)⟩⟩]
def state64 : List Endpoint := [⟨46, true, (174359/1000000)⟩, ⟨789, true, (137751/1000000)⟩, ⟨479, true, (2747/20000)⟩, ⟨137, true, (148737/1000000)⟩, ⟨127, true, (156743/1000000)⟩, ⟨589, true, (7027/50000)⟩, ⟨59, true, (64459/500000)⟩, ⟨489, true, (3713/25000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 73, [74, 95, 41, 94, 78, 93, 51], ⟨79, true, (19917/200000)⟩⟩, ⟨.polynomial 87, [91, 45, 83, 27, 31, 92, 67], ⟨267, true, (10803/100000)⟩⟩, ⟨.polynomial 84, [92, 45, 83, 28, 11, 93, 68], ⟨269, true, (76679/500000)⟩⟩, ⟨.polynomial 14, [84, 30, 23, 52, 27, 89, 65], ⟨36, true, (6347/50000)⟩⟩, ⟨.polynomial 74, [26, 12, 95, 92, 25, 90, 75], ⟨568, true, (4283/31250)⟩⟩, ⟨.polynomial 16, [96, 23, 48, 91, 25, 13, 76], ⟨689, true, (175151/1000000)⟩⟩, ⟨.polynomial 17, [16, 55, 87, 93, 20, 92, 68], ⟨136, true, (30733/200000)⟩⟩, ⟨.polynomial 76, [49, 97, 22, 93, 90, 40, 59], ⟨268, true, (2613/25000)⟩⟩]
def state65 : List Endpoint := [⟨268, true, (2613/25000)⟩, ⟨136, true, (30733/200000)⟩, ⟨689, true, (175151/1000000)⟩, ⟨568, true, (4283/31250)⟩, ⟨36, true, (6347/50000)⟩, ⟨269, true, (76679/500000)⟩, ⟨267, true, (10803/100000)⟩, ⟨79, true, (19917/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 19, [85, 20, 81, 24, 50, 88, 65], ⟨478, true, (10099/62500)⟩⟩, ⟨.polynomial 24, [96, 100, 105, 1, 106, 85, 80], ⟨168, true, (9271/62500)⟩⟩, ⟨.polynomial 27, [35, 83, 106, 23, 57, 1, 62], ⟨78, true, (6737/40000)⟩⟩, ⟨.polynomial 29, [43, 11, 97], ⟨24, true, (217431/500000)⟩⟩, ⟨.polynomial 78, [44, 103, 4], ⟨28, true, (365023/1000000)⟩⟩, ⟨.polynomial 30, [9, 104, 48], ⟨38, true, (8741/25000)⟩⟩, ⟨.polynomial 31, [43, 13, 94], ⟨39, true, (76681/200000)⟩⟩, ⟨.polynomial 32, [110, 14, 17], ⟨49, true, (65987/200000)⟩⟩]
def state66 : List Endpoint := [⟨49, true, (65987/200000)⟩, ⟨39, true, (76681/200000)⟩, ⟨38, true, (8741/25000)⟩, ⟨28, true, (365023/1000000)⟩, ⟨24, true, (217431/500000)⟩, ⟨78, true, (6737/40000)⟩, ⟨168, true, (9271/62500)⟩, ⟨478, true, (10099/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 33, [110, 5, 54], ⟨58, true, (27803/62500)⟩⟩, ⟨.polynomial 79, [45, 16, 89], ⟨69, true, (40437/125000)⟩⟩, ⟨.polynomial 34, [7, 17, 19], ⟨89, true, (405761/1000000)⟩⟩, ⟨.polynomial 88, [105, 17, 59], ⟨247, true, (357041/1000000)⟩⟩, ⟨.polynomial 85, [72, 23, 97], ⟨347, false, (632077/1000000)⟩⟩, ⟨.polynomial 39, [98, 12, 94], ⟨148, true, (5431/15625)⟩⟩, ⟨.polynomial 41, [39, 82], ⟨357, true, (99707/500000)⟩⟩, ⟨.polynomial 81, [33, 42], ⟨149, true, (70867/500000)⟩⟩]
def state67 : List Endpoint := [⟨149, true, (70867/500000)⟩, ⟨357, true, (99707/500000)⟩, ⟨148, true, (5431/15625)⟩, ⟨347, false, (632077/1000000)⟩, ⟨247, true, (357041/1000000)⟩, ⟨89, true, (405761/1000000)⟩, ⟨69, true, (40437/125000)⟩, ⟨58, true, (27803/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 86, [64, 58], ⟨567, true, (100471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [96, 111, 25, 57, 95, 90], ⟨56, false, (941/1600)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [95, 18, 117, 58, 122, 113, 4], ⟨146, true, (36721/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 19, 118, 59, 122, 7, 18], ⟨467, true, (156483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [97, 20, 119, 60, 121, 32, 101], ⟨167, true, (103441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [96, 6, 123, 58, 95, 88], ⟨378, false, (473241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [96, 65, 121, 26, 53, 115, 109], ⟨456, true, (15329/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [97, 66, 122, 27, 15, 47, 38], ⟨469, true, (243229/1000000)⟩⟩]
def state68 : List Endpoint := [⟨469, true, (243229/1000000)⟩, ⟨456, true, (15329/100000)⟩, ⟨378, false, (473241/1000000)⟩, ⟨167, true, (103441/1000000)⟩, ⟨467, true, (156483/1000000)⟩, ⟨146, true, (36721/100000)⟩, ⟨56, false, (941/1600)⟩, ⟨567, true, (100471/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨469, true, (243229/1000000)⟩, ⟨456, true, (15329/100000)⟩, ⟨378, false, (473241/1000000)⟩, ⟨167, true, (103441/1000000)⟩, ⟨467, true, (156483/1000000)⟩, ⟨146, true, (36721/100000)⟩, ⟨56, false, (941/1600)⟩, ⟨567, true, (100471/1000000)⟩, ⟨149, true, (70867/500000)⟩, ⟨148, true, (5431/15625)⟩, ⟨347, false, (632077/1000000)⟩, ⟨89, true, (405761/1000000)⟩, ⟨69, true, (40437/125000)⟩, ⟨58, true, (27803/62500)⟩, ⟨39, true, (76681/200000)⟩, ⟨38, true, (8741/25000)⟩, ⟨28, true, (365023/1000000)⟩, ⟨24, true, (217431/500000)⟩, ⟨78, true, (6737/40000)⟩, ⟨168, true, (9271/62500)⟩, ⟨478, true, (10099/62500)⟩, ⟨268, true, (2613/25000)⟩, ⟨136, true, (30733/200000)⟩, ⟨689, true, (175151/1000000)⟩, ⟨568, true, (4283/31250)⟩, ⟨36, true, (6347/50000)⟩, ⟨269, true, (76679/500000)⟩, ⟨267, true, (10803/100000)⟩, ⟨79, true, (19917/200000)⟩, ⟨46, true, (174359/1000000)⟩, ⟨789, true, (137751/1000000)⟩, ⟨479, true, (2747/20000)⟩, ⟨127, true, (156743/1000000)⟩, ⟨589, true, (7027/50000)⟩, ⟨239, true, (135727/1000000)⟩, ⟨169, true, (326301/1000000)⟩, ⟨378, true, (81247/250000)⟩, ⟨146, false, (578641/1000000)⟩, ⟨45, true, (80849/250000)⟩, ⟨67, true, (130911/1000000)⟩, ⟨27, true, (85549/500000)⟩, ⟨126, true, (203447/1000000)⟩, ⟨69, false, (617281/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨29, false, (286554853/500000000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 41, 42, 45, 51, 55, 60, 63, 65, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [60, 31, 28, 91, 87, 72, 23], ⟨678, true, (102369/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 40, 91, 89, 71, 36], ⟨179, true, (129891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 70, 30, 41, 40, 3, 76], ⟨457, true, (68719/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [45, 71, 31, 42, 16, 27, 36], ⟨578, true, (184167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [63, 9, 45, 86, 68, 64, 92], ⟨69, false, (617209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 10, 46, 87, 50, 85], ⟨346, true, (1489/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 11, 47, 88, 63, 57], ⟨169, false, (243369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [53, 11, 34, 89, 100, 99, 96], ⟨16, true, (127219/1000000)⟩⟩]
def state69 : List Endpoint := [⟨16, true, (127219/1000000)⟩, ⟨169, false, (243369/500000)⟩, ⟨346, true, (1489/12500)⟩, ⟨69, false, (617209/1000000)⟩, ⟨578, true, (184167/1000000)⟩, ⟨457, true, (68719/500000)⟩, ⟨179, true, (129891/1000000)⟩, ⟨678, true, (102369/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 12, 35, 90, 93, 87, 44], ⟨368, true, (64871/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [57, 14, 31, 3, 65, 56], ⟨456, false, (72833/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 14, 88, 4, 54, 93, 42], ⟨126, true, (203479/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 10, 2, 89, 105, 51, 27], ⟨26, true, (41967/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [49, 15, 16, 85, 92, 34], ⟨137, true, (3719/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [65, 82, 33, 86, 30, 106, 29], ⟨27, true, (171391/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 82, 12, 17, 58, 100, 48], ⟨237, true, (104967/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [65, 45, 13, 84, 58, 30, 29], ⟨37, true, (95473/500000)⟩⟩]
def state70 : List Endpoint := [⟨37, true, (95473/500000)⟩, ⟨237, true, (104967/1000000)⟩, ⟨27, true, (171391/1000000)⟩, ⟨137, true, (3719/25000)⟩, ⟨26, true, (41967/250000)⟩, ⟨126, true, (203479/1000000)⟩, ⟨456, false, (72833/200000)⟩, ⟨368, true, (64871/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [66, 46, 14, 85, 8, 103, 28], ⟨67, true, (16373/125000)⟩⟩, ⟨.polynomial 45, [5, 46, 99], ⟨24, true, (435227/1000000)⟩⟩, ⟨.polynomial 82, [6, 105, 39], ⟨28, true, (91347/250000)⟩⟩, ⟨.polynomial 46, [44, 48, 13], ⟨34, true, (420419/1000000)⟩⟩, ⟨.polynomial 47, [82, 107, 11], ⟨36, false, (326349/1000000)⟩⟩, ⟨.polynomial 48, [5, 49, 97], ⟨39, true, (383531/1000000)⟩⟩, ⟨.polynomial 49, [113, 112, 19], ⟨45, true, (161719/500000)⟩⟩, ⟨.polynomial 50, [113, 6, 30], ⟨56, true, (64891/200000)⟩⟩]
def state71 : List Endpoint := [⟨56, true, (64891/200000)⟩, ⟨45, true, (161719/500000)⟩, ⟨39, true, (383531/1000000)⟩, ⟨36, false, (326349/1000000)⟩, ⟨34, true, (420419/1000000)⟩, ⟨28, true, (91347/250000)⟩, ⟨24, true, (435227/1000000)⟩, ⟨67, true, (16373/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨56, true, (64891/200000)⟩, ⟨45, true, (161719/500000)⟩, ⟨39, true, (383531/1000000)⟩, ⟨36, false, (326349/1000000)⟩, ⟨34, true, (420419/1000000)⟩, ⟨28, true, (91347/250000)⟩, ⟨24, true, (435227/1000000)⟩, ⟨67, true, (16373/125000)⟩, ⟨37, true, (95473/500000)⟩, ⟨237, true, (104967/1000000)⟩, ⟨27, true, (171391/1000000)⟩, ⟨137, true, (3719/25000)⟩, ⟨26, true, (41967/250000)⟩, ⟨126, true, (203479/1000000)⟩, ⟨456, false, (72833/200000)⟩, ⟨368, true, (64871/500000)⟩, ⟨16, true, (127219/1000000)⟩, ⟨346, true, (1489/12500)⟩, ⟨69, false, (617209/1000000)⟩, ⟨578, true, (184167/1000000)⟩, ⟨179, true, (129891/1000000)⟩, ⟨678, true, (102369/1000000)⟩, ⟨469, true, (243229/1000000)⟩, ⟨167, true, (103441/1000000)⟩, ⟨467, true, (156483/1000000)⟩, ⟨149, true, (70867/500000)⟩, ⟨148, true, (5431/15625)⟩, ⟨89, true, (405761/1000000)⟩, ⟨78, true, (6737/40000)⟩, ⟨168, true, (9271/62500)⟩, ⟨136, true, (30733/200000)⟩, ⟨689, true, (175151/1000000)⟩, ⟨36, true, (6347/50000)⟩, ⟨269, true, (76679/500000)⟩, ⟨79, true, (19917/200000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (103618611/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 27, 28, 32, 33, 35, 42, 43, 46, 47, 49, 50, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 51, [81, 28, 19], ⟨58, true, (55699/125000)⟩⟩, ⟨.polynomial 52, [8, 35, 60], ⟨69, true, (323569/1000000)⟩⟩, ⟨.polynomial 53, [53, 75, 15], ⟨146, false, (578609/1000000)⟩⟩, ⟨.polynomial 54, [76, 36, 25], ⟨249, true, (489587/1000000)⟩⟩, ⟨.polynomial 55, [21, 73, 28], ⟨347, true, (368603/1000000)⟩⟩, ⟨.polynomial 56, [22, 73, 27], ⟨349, true, (455349/1000000)⟩⟩, ⟨.polynomial 57, [36, 21, 35], ⟨138, true, (431743/1000000)⟩⟩, ⟨.polynomial 58, [18, 74, 27], ⟨139, true, (371651/1000000)⟩⟩]
def state72 : List Endpoint := [⟨139, true, (371651/1000000)⟩, ⟨138, true, (431743/1000000)⟩, ⟨349, true, (455349/1000000)⟩, ⟨347, true, (368603/1000000)⟩, ⟨249, true, (489587/1000000)⟩, ⟨146, false, (578609/1000000)⟩, ⟨69, true, (323569/1000000)⟩, ⟨58, true, (55699/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [77, 23, 29], ⟨378, true, (325111/1000000)⟩⟩, ⟨.polynomial 60, [24, 77, 40], ⟨389, true, (397893/1000000)⟩⟩, ⟨.polynomial 62, [72, 29, 70], ⟨158, true, (370167/1000000)⟩⟩, ⟨.polynomial 63, [34, 31, 70], ⟨169, true, (81583/250000)⟩⟩, ⟨.polynomial 64, [97, 80, 14, 89, 15], ⟨239, true, (135797/1000000)⟩⟩, ⟨.polynomial 8, [50, 39, 87, 83, 53], ⟨248, true, (58433/500000)⟩⟩, ⟨.polynomial 66, [80, 39, 79, 40, 53], ⟨489, true, (74357/500000)⟩⟩, ⟨.polynomial 67, [16, 76, 56, 80, 54], ⟨59, true, (128931/1000000)⟩⟩]
def state73 : List Endpoint := [⟨59, true, (128931/1000000)⟩, ⟨489, true, (74357/500000)⟩, ⟨248, true, (58433/500000)⟩, ⟨239, true, (135797/1000000)⟩, ⟨169, true, (81583/250000)⟩, ⟨158, true, (370167/1000000)⟩, ⟨389, true, (397893/1000000)⟩, ⟨378, true, (325111/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 68, [82, 77, 81, 5, 55], ⟨589, true, (70383/500000)⟩⟩, ⟨.polynomial 69, [91, 40, 30, 81, 14], ⟨127, true, (6271/40000)⟩⟩, ⟨.polynomial 83, [89, 41, 48, 82, 15], ⟨137, true, (4649/31250)⟩⟩, ⟨.polynomial 71, [14, 3, 86, 20, 13, 100, 74], ⟨479, true, (137503/1000000)⟩⟩, ⟨.polynomial 72, [11, 4, 10, 101, 87, 19, 75], ⟨789, true, (137973/1000000)⟩⟩, ⟨.polynomial 13, [92, 99, 47, 53, 91, 37, 67], ⟨46, true, (174631/1000000)⟩⟩, ⟨.polynomial 73, [83, 104, 47, 103, 87, 102, 61], ⟨79, true, (19921/200000)⟩⟩, ⟨.polynomial 87, [100, 51, 92, 28, 32, 101, 77], ⟨267, true, (10819/100000)⟩⟩]
def state74 : List Endpoint := [⟨267, true, (10819/100000)⟩, ⟨79, true, (19921/200000)⟩, ⟨46, true, (174631/1000000)⟩, ⟨789, true, (137973/1000000)⟩, ⟨479, true, (137503/1000000)⟩, ⟨137, true, (4649/31250)⟩, ⟨127, true, (6271/40000)⟩, ⟨589, true, (70383/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 84, [101, 51, 92, 29, 11, 102, 78], ⟨269, true, (15361/100000)⟩⟩, ⟨.polynomial 14, [93, 31, 23, 62, 27, 98, 75], ⟨36, true, (127077/1000000)⟩⟩, ⟨.polynomial 74, [26, 12, 104, 101, 25, 99, 84], ⟨568, true, (34339/250000)⟩⟩, ⟨.polynomial 16, [105, 23, 54, 100, 25, 13, 85], ⟨689, true, (4387/25000)⟩⟩, ⟨.polynomial 17, [16, 65, 96, 102, 20, 101, 78], ⟨136, true, (6147/40000)⟩⟩, ⟨.polynomial 76, [55, 106, 22, 102, 99, 42, 69], ⟨268, true, (523/5000)⟩⟩, ⟨.polynomial 19, [94, 20, 90, 24, 56, 97, 75], ⟨478, true, (3237/20000)⟩⟩, ⟨.polynomial 24, [105, 109, 114, 1, 115, 94, 89], ⟨168, true, (9273/62500)⟩⟩]
def state75 : List Endpoint := [⟨168, true, (9273/62500)⟩, ⟨478, true, (3237/20000)⟩, ⟨268, true, (523/5000)⟩, ⟨136, true, (6147/40000)⟩, ⟨689, true, (4387/25000)⟩, ⟨568, true, (34339/250000)⟩, ⟨36, true, (127077/1000000)⟩, ⟨269, true, (15361/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨168, true, (9273/62500)⟩, ⟨478, true, (3237/20000)⟩, ⟨268, true, (523/5000)⟩, ⟨136, true, (6147/40000)⟩, ⟨689, true, (4387/25000)⟩, ⟨568, true, (34339/250000)⟩, ⟨36, true, (127077/1000000)⟩, ⟨269, true, (15361/100000)⟩, ⟨267, true, (10819/100000)⟩, ⟨79, true, (19921/200000)⟩, ⟨46, true, (174631/1000000)⟩, ⟨789, true, (137973/1000000)⟩, ⟨479, true, (137503/1000000)⟩, ⟨137, true, (4649/31250)⟩, ⟨127, true, (6271/40000)⟩, ⟨589, true, (70383/500000)⟩, ⟨489, true, (74357/500000)⟩, ⟨239, true, (135797/1000000)⟩, ⟨169, true, (81583/250000)⟩, ⟨378, true, (325111/1000000)⟩, ⟨349, true, (455349/1000000)⟩, ⟨347, true, (368603/1000000)⟩, ⟨146, false, (578609/1000000)⟩, ⟨45, true, (161719/500000)⟩, ⟨34, true, (420419/1000000)⟩, ⟨67, true, (16373/125000)⟩, ⟨37, true, (95473/500000)⟩, ⟨27, true, (171391/1000000)⟩, ⟨26, true, (41967/250000)⟩, ⟨126, true, (203479/1000000)⟩, ⟨456, false, (72833/200000)⟩, ⟨368, true, (64871/500000)⟩, ⟨69, false, (617209/1000000)⟩, ⟨578, true, (184167/1000000)⟩, ⟨467, true, (156483/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨149, false, (58427/125000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨129, false, (7147006753/12500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2553/20000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 33, 36, 39, 40, 42, 44, 45, 46, 47, 50, 51, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 27, [24, 60, 81, 19, 35, 1, 40], ⟨78, true, (33719/200000)⟩⟩, ⟨.polynomial 29, [29, 11, 73], ⟨24, true, (435499/1000000)⟩⟩, ⟨.polynomial 78, [30, 78, 4], ⟨28, true, (91367/250000)⟩⟩, ⟨.polynomial 30, [9, 79, 34], ⟨38, true, (349819/1000000)⟩⟩, ⟨.polynomial 31, [30, 13, 70], ⟨39, true, (383551/1000000)⟩⟩, ⟨.polynomial 32, [85, 14, 17], ⟨49, true, (82527/250000)⟩⟩, ⟨.polynomial 33, [85, 5, 39], ⟨58, true, (222881/500000)⟩⟩, ⟨.polynomial 79, [32, 16, 66], ⟨69, true, (323589/1000000)⟩⟩]
def state76 : List Endpoint := [⟨69, true, (323589/1000000)⟩, ⟨58, true, (222881/500000)⟩, ⟨49, true, (82527/250000)⟩, ⟨39, true, (383551/1000000)⟩, ⟨38, true, (349819/1000000)⟩, ⟨28, true, (91367/250000)⟩, ⟨24, true, (435499/1000000)⟩, ⟨78, true, (33719/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 34, [7, 17, 19], ⟨89, true, (406173/1000000)⟩⟩, ⟨.polynomial 88, [81, 17, 43], ⟨247, true, (357673/1000000)⟩⟩, ⟨.polynomial 85, [50, 23, 73], ⟨347, false, (316023/500000)⟩⟩, ⟨.polynomial 39, [74, 12, 71], ⟨148, true, (6957/20000)⟩⟩, ⟨.polynomial 41, [33, 60], ⟨357, true, (199687/1000000)⟩⟩, ⟨.polynomial 81, [31, 35], ⟨149, true, (70879/500000)⟩⟩, ⟨.polynomial 86, [48, 44], ⟨567, true, (50389/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [73, 87, 25, 43, 72, 68], ⟨56, false, (294053/500000)⟩⟩]
def state77 : List Endpoint := [⟨56, false, (294053/500000)⟩, ⟨567, true, (50389/500000)⟩, ⟨149, true, (70879/500000)⟩, ⟨357, true, (199687/1000000)⟩, ⟨148, true, (6957/20000)⟩, ⟨347, false, (316023/500000)⟩, ⟨247, true, (357673/1000000)⟩, ⟨89, true, (406173/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 18, 92, 44, 97, 89, 4], ⟨146, true, (367333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 19, 93, 45, 97, 7, 18], ⟨467, true, (156709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 20, 94, 46, 96, 32, 78], ⟨167, true, (51723/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [74, 6, 98, 45, 73, 66], ⟨378, false, (47323/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [74, 51, 96, 26, 43, 91, 85], ⟨456, true, (153317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 52, 97, 27, 15, 41, 37], ⟨469, true, (243509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [74, 34, 31, 102, 98, 84, 26], ⟨678, true, (51203/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 48, 102, 100, 84, 41], ⟨179, true, (129897/1000000)⟩⟩]
def state78 : List Endpoint := [⟨179, true, (129897/1000000)⟩, ⟨678, true, (51203/500000)⟩, ⟨469, true, (243509/1000000)⟩, ⟨456, true, (153317/1000000)⟩, ⟨378, false, (47323/100000)⟩, ⟨167, true, (51723/500000)⟩, ⟨467, true, (156709/1000000)⟩, ⟨146, true, (367333/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 83, 33, 49, 47, 3, 88], ⟨457, true, (27491/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [57, 84, 34, 50, 18, 30, 40], ⟨578, true, (184549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 9, 55, 98, 63, 96], ⟨346, true, (23827/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 10, 56, 99, 76, 70], ⟨169, false, (97347/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [66, 10, 36, 100, 110, 109, 106], ⟨16, true, (12727/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [67, 11, 37, 101, 103, 98, 48], ⟨368, true, (129761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [70, 13, 33, 3, 78, 69], ⟨456, false, (364157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 13, 99, 4, 67, 104, 45], ⟨126, true, (203491/1000000)⟩⟩]
def state79 : List Endpoint := [⟨126, true, (203491/1000000)⟩, ⟨456, false, (364157/1000000)⟩, ⟨368, true, (129761/1000000)⟩, ⟨16, true, (12727/100000)⟩, ⟨169, false, (97347/200000)⟩, ⟨346, true, (23827/200000)⟩, ⟨578, true, (184549/1000000)⟩, ⟨457, true, (27491/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨126, true, (203491/1000000)⟩, ⟨456, false, (364157/1000000)⟩, ⟨368, true, (129761/1000000)⟩, ⟨16, true, (12727/100000)⟩, ⟨169, false, (97347/200000)⟩, ⟨346, true, (23827/200000)⟩, ⟨578, true, (184549/1000000)⟩, ⟨457, true, (27491/200000)⟩, ⟨179, true, (129897/1000000)⟩, ⟨678, true, (51203/500000)⟩, ⟨469, true, (243509/1000000)⟩, ⟨378, false, (47323/100000)⟩, ⟨167, true, (51723/500000)⟩, ⟨467, true, (156709/1000000)⟩, ⟨149, true, (70879/500000)⟩, ⟨148, true, (6957/20000)⟩, ⟨89, true, (406173/1000000)⟩, ⟨69, true, (323589/1000000)⟩, ⟨39, true, (383551/1000000)⟩, ⟨38, true, (349819/1000000)⟩, ⟨28, true, (91367/250000)⟩, ⟨24, true, (435499/1000000)⟩, ⟨78, true, (33719/200000)⟩, ⟨168, true, (9273/62500)⟩, ⟨478, true, (3237/20000)⟩, ⟨268, true, (523/5000)⟩, ⟨136, true, (6147/40000)⟩, ⟨689, true, (4387/25000)⟩, ⟨36, true, (127077/1000000)⟩, ⟨269, true, (15361/100000)⟩, ⟨79, true, (19921/200000)⟩, ⟨46, true, (174631/1000000)⟩, ⟨789, true, (137973/1000000)⟩, ⟨239, true, (135797/1000000)⟩, ⟨146, false, (578609/1000000)⟩, ⟨27, true, (171391/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨15, true, (100789/1000000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨148, false, (728288285613/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 20, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 49, 54, 59, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [11, 9, 2, 67, 81, 35, 20], ⟨26, true, (4201/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [35, 13, 14, 63, 70, 27], ⟨137, true, (18597/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [46, 61, 26, 64, 23, 82, 22], ⟨27, true, (171529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 61, 11, 15, 40, 76, 36], ⟨237, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [47, 36, 12, 63, 40, 23, 22], ⟨37, true, (95501/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [48, 37, 13, 64, 8, 79, 22], ⟨67, true, (65509/500000)⟩⟩, ⟨.polynomial 45, [5, 37, 76], ⟨24, true, (435671/1000000)⟩⟩, ⟨.polynomial 82, [6, 81, 32], ⟨28, true, (9141/25000)⟩⟩]
def state80 : List Endpoint := [⟨28, true, (9141/25000)⟩, ⟨24, true, (435671/1000000)⟩, ⟨67, true, (65509/500000)⟩, ⟨37, true, (95501/500000)⟩, ⟨237, true, (52491/500000)⟩, ⟨27, true, (171529/1000000)⟩, ⟨137, true, (18597/125000)⟩, ⟨26, true, (4201/25000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 48, [3, 38, 73], ⟨39, true, (383607/1000000)⟩⟩, ⟨.polynomial 49, [87, 86, 16], ⟨45, true, (64691/200000)⟩⟩, ⟨.polynomial 51, [87, 32, 16], ⟨58, true, (6971/15625)⟩⟩, ⟨.polynomial 52, [5, 41, 69], ⟨69, true, (323623/1000000)⟩⟩, ⟨.polynomial 53, [62, 82, 12], ⟨146, false, (578597/1000000)⟩⟩, ⟨.polynomial 54, [83, 42, 23], ⟨249, true, (490119/1000000)⟩⟩, ⟨.polynomial 55, [19, 81, 27], ⟨347, true, (92211/250000)⟩⟩, ⟨.polynomial 56, [20, 81, 25], ⟨349, true, (113911/250000)⟩⟩]
def state81 : List Endpoint := [⟨349, true, (113911/250000)⟩, ⟨347, true, (92211/250000)⟩, ⟨249, true, (490119/1000000)⟩, ⟨146, false, (578597/1000000)⟩, ⟨69, true, (323623/1000000)⟩, ⟨58, true, (6971/15625)⟩, ⟨45, true, (64691/200000)⟩, ⟨39, true, (383607/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 57, [42, 18, 39], ⟨138, true, (107951/250000)⟩⟩, ⟨.polynomial 58, [15, 82, 25], ⟨139, true, (371673/1000000)⟩⟩, ⟨.polynomial 59, [85, 20, 27], ⟨378, true, (325167/1000000)⟩⟩, ⟨.polynomial 60, [21, 85, 46], ⟨389, true, (398241/1000000)⟩⟩, ⟨.polynomial 63, [32, 28, 78], ⟨169, true, (326343/1000000)⟩⟩, ⟨.polynomial 8, [59, 36, 92, 89, 62], ⟨248, true, (116899/1000000)⟩⟩, ⟨.polynomial 66, [86, 36, 85, 37, 62], ⟨489, true, (74401/500000)⟩⟩, ⟨.polynomial 67, [13, 83, 65, 86, 63], ⟨59, true, (16117/125000)⟩⟩]
def state82 : List Endpoint := [⟨59, true, (16117/125000)⟩, ⟨489, true, (74401/500000)⟩, ⟨248, true, (116899/1000000)⟩, ⟨169, true, (326343/1000000)⟩, ⟨389, true, (398241/1000000)⟩, ⟨378, true, (325167/1000000)⟩, ⟨139, true, (371673/1000000)⟩, ⟨138, true, (107951/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 69, [95, 36, 24, 86, 11], ⟨127, true, (78393/500000)⟩⟩, ⟨.polynomial 83, [94, 37, 51, 87, 12], ⟨137, true, (148779/1000000)⟩⟩, ⟨.polynomial 71, [11, 2, 91, 16, 10, 103, 80], ⟨479, true, (68787/500000)⟩⟩, ⟨.polynomial 72, [8, 3, 7, 104, 92, 16, 81], ⟨789, true, (138079/1000000)⟩⟩, ⟨.polynomial 13, [97, 102, 43, 56, 96, 31, 74], ⟨46, true, (43689/250000)⟩⟩, ⟨.polynomial 73, [89, 107, 43, 106, 92, 105, 69], ⟨79, true, (24903/250000)⟩⟩, ⟨.polynomial 87, [103, 52, 97, 22, 26, 104, 83], ⟨267, true, (13533/125000)⟩⟩, ⟨.polynomial 14, [97, 24, 19, 69, 22, 101, 80], ⟨36, true, (63569/500000)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (63569/500000)⟩, ⟨267, true, (13533/125000)⟩, ⟨79, true, (24903/250000)⟩, ⟨46, true, (43689/250000)⟩, ⟨789, true, (138079/1000000)⟩, ⟨479, true, (68787/500000)⟩, ⟨137, true, (148779/1000000)⟩, ⟨127, true, (78393/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨36, true, (63569/500000)⟩, ⟨267, true, (13533/125000)⟩, ⟨79, true, (24903/250000)⟩, ⟨46, true, (43689/250000)⟩, ⟨789, true, (138079/1000000)⟩, ⟨479, true, (68787/500000)⟩, ⟨137, true, (148779/1000000)⟩, ⟨127, true, (78393/500000)⟩, ⟨489, true, (74401/500000)⟩, ⟨248, true, (116899/1000000)⟩, ⟨169, true, (326343/1000000)⟩, ⟨389, true, (398241/1000000)⟩, ⟨378, true, (325167/1000000)⟩, ⟨139, true, (371673/1000000)⟩, ⟨138, true, (107951/250000)⟩, ⟨349, true, (113911/250000)⟩, ⟨347, true, (92211/250000)⟩, ⟨249, true, (490119/1000000)⟩, ⟨69, true, (323623/1000000)⟩, ⟨67, true, (65509/500000)⟩, ⟨37, true, (95501/500000)⟩, ⟨27, true, (171529/1000000)⟩, ⟨26, true, (4201/25000)⟩, ⟨126, true, (203491/1000000)⟩, ⟨456, false, (364157/1000000)⟩, ⟨368, true, (129761/1000000)⟩, ⟨467, true, (156709/1000000)⟩, ⟨148, true, (6957/20000)⟩, ⟨89, true, (406173/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (58743152519/125000000000)⟩, ⟨345, false, (29299913533/62500000000)⟩, ⟨249, false, (437237/500000)⟩, ⟨124, false, (437543989047/500000000000)⟩, ⟨49, false, (12741291569/15625000000)⟩, ⟨45, false, (2552500349/3906250000)⟩, ⟨38, false, (68636365411/125000000000)⟩, ⟨35, false, (17447/20000)⟩, ⟨28, false, (70970649061/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 26, 27, 29, 31, 32, 33, 34, 45, 47, 48, 68, 69, 70, 71, 72, 73, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 16, [62, 17, 28, 58, 18, 9, 47], ⟨689, true, (10977/62500)⟩⟩, ⟨.polynomial 17, [11, 32, 55, 60, 14, 59, 40], ⟨136, true, (153679/1000000)⟩⟩, ⟨.polynomial 76, [29, 63, 16, 60, 58, 25, 36], ⟨268, true, (26159/250000)⟩⟩, ⟨.polynomial 19, [55, 14, 52, 18, 30, 56, 39], ⟨478, true, (40493/250000)⟩⟩, ⟨.polynomial 24, [63, 66, 71, 1, 72, 55, 51], ⟨168, true, (148383/1000000)⟩⟩, ⟨.polynomial 78, [27, 67, 2], ⟨28, true, (91419/250000)⟩⟩, ⟨.polynomial 30, [6, 68, 31], ⟨38, true, (349899/1000000)⟩⟩, ⟨.polynomial 31, [27, 9, 60], ⟨39, true, (191807/500000)⟩⟩]
def state84 : List Endpoint := [⟨39, true, (191807/500000)⟩, ⟨38, true, (349899/1000000)⟩, ⟨28, true, (91419/250000)⟩, ⟨168, true, (148383/1000000)⟩, ⟨478, true, (40493/250000)⟩, ⟨268, true, (26159/250000)⟩, ⟨136, true, (153679/1000000)⟩, ⟨689, true, (10977/62500)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 32, [74, 10, 13], ⟨49, true, (165093/500000)⟩⟩, ⟨.polynomial 79, [28, 11, 57], ⟨69, true, (32363/100000)⟩⟩, ⟨.polynomial 88, [68, 11, 36], ⟨247, true, (357973/1000000)⟩⟩, ⟨.polynomial 85, [45, 17, 63], ⟨347, false, (126407/200000)⟩⟩, ⟨.polynomial 39, [64, 8, 61], ⟨148, true, (86993/250000)⟩⟩, ⟨.polynomial 41, [29, 51], ⟨357, true, (99909/500000)⟩⟩, ⟨.polynomial 86, [40, 38], ⟨567, true, (4037/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [62, 73, 18, 37, 61, 57], ⟨56, false, (588097/1000000)⟩⟩]
def state85 : List Endpoint := [⟨56, false, (588097/1000000)⟩, ⟨567, true, (4037/40000)⟩, ⟨357, true, (99909/500000)⟩, ⟨148, true, (86993/250000)⟩, ⟨347, false, (126407/200000)⟩, ⟨247, true, (357973/1000000)⟩, ⟨69, true, (32363/100000)⟩, ⟨49, true, (165093/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 13, 78, 38, 83, 75, 3], ⟨146, true, (36739/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 14, 79, 39, 83, 6, 13], ⟨467, true, (9801/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [62, 4, 83, 38, 61, 55], ⟨378, false, (18929/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [62, 44, 81, 19, 10, 34, 27], ⟨469, true, (60909/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [61, 25, 22, 86, 82, 71, 19], ⟨678, true, (12803/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 40, 86, 84, 71, 31], ⟨179, true, (1299/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 5, 45, 80, 53, 79], ⟨346, true, (59571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [55, 5, 24, 81, 91, 90, 87], ⟨16, true, (127293/1000000)⟩⟩]
def state86 : List Endpoint := [⟨16, true, (127293/1000000)⟩, ⟨346, true, (59571/500000)⟩, ⟨179, true, (1299/10000)⟩, ⟨678, true, (12803/125000)⟩, ⟨469, true, (60909/250000)⟩, ⟨378, false, (18929/40000)⟩, ⟨467, true, (9801/62500)⟩, ⟨146, true, (36739/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨16, true, (127293/1000000)⟩, ⟨346, true, (59571/500000)⟩, ⟨179, true, (1299/10000)⟩, ⟨678, true, (12803/125000)⟩, ⟨469, true, (60909/250000)⟩, ⟨378, false, (18929/40000)⟩, ⟨467, true, (9801/62500)⟩, ⟨148, true, (86993/250000)⟩, ⟨347, false, (126407/200000)⟩, ⟨69, true, (32363/100000)⟩, ⟨39, true, (191807/500000)⟩, ⟨38, true, (349899/1000000)⟩, ⟨28, true, (91419/250000)⟩, ⟨168, true, (148383/1000000)⟩, ⟨136, true, (153679/1000000)⟩, ⟨689, true, (10977/62500)⟩, ⟨267, true, (13533/125000)⟩, ⟨79, true, (24903/250000)⟩, ⟨46, true, (43689/250000)⟩, ⟨789, true, (138079/1000000)⟩, ⟨127, true, (78393/500000)⟩, ⟨378, true, (325167/1000000)⟩, ⟨27, true, (171529/1000000)⟩, ⟨13, true, (108223/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨247, false, (587197/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (436907/500000)⟩, ⟨189, false, (2689188213/3906250000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (437237/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 11, 12, 14, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 31, 36, 45, 53, 54, 55, 56, 57, 58, 59, 60, 63, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 92, 93] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [26, 6, 16, 41, 43, 39, 21], ⟨368, true, (12977/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 7, 39, 2, 25, 43, 21], ⟨126, true, (40699/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [7, 5, 1, 40, 51, 24, 14], ⟨26, true, (168121/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [32, 22, 5, 36, 26, 14, 13], ⟨37, true, (191027/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [33, 23, 6, 37, 4, 49, 13], ⟨67, true, (131033/1000000)⟩⟩, ⟨.polynomial 45, [2, 23, 46], ⟨24, true, (435877/1000000)⟩⟩, ⟨.polynomial 48, [2, 23, 42], ⟨39, true, (383639/1000000)⟩⟩, ⟨.polynomial 52, [2, 24, 39], ⟨69, true, (64729/200000)⟩⟩]
def state87 : List Endpoint := [⟨69, true, (64729/200000)⟩, ⟨39, true, (383639/1000000)⟩, ⟨24, true, (435877/1000000)⟩, ⟨67, true, (131033/1000000)⟩, ⟨37, true, (191027/1000000)⟩, ⟨26, true, (168121/1000000)⟩, ⟨126, true, (40699/200000)⟩, ⟨368, true, (12977/100000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 55, [9, 46, 14], ⟨347, true, (184479/500000)⟩⟩, ⟨.polynomial 56, [10, 46, 13], ⟨349, true, (227889/500000)⟩⟩, ⟨.polynomial 57, [24, 9, 23], ⟨138, true, (53979/125000)⟩⟩, ⟨.polynomial 60, [10, 48, 26], ⟨389, true, (199201/500000)⟩⟩, ⟨.polynomial 14, [49, 6, 4, 37, 5, 53, 43], ⟨36, true, (127167/1000000)⟩⟩, ⟨.polynomial 76, [20, 57, 2, 54, 52, 11, 41], ⟨268, true, (26163/250000)⟩⟩, ⟨.polynomial 19, [49, 2, 47, 4, 21, 50, 44], ⟨478, true, (162029/1000000)⟩⟩, ⟨.polynomial 78, [12, 60, 1], ⟨28, true, (365773/1000000)⟩⟩]
def state88 : List Endpoint := [⟨28, true, (365773/1000000)⟩, ⟨478, true, (162029/1000000)⟩, ⟨268, true, (26163/250000)⟩, ⟨36, true, (127167/1000000)⟩, ⟨389, true, (199201/500000)⟩, ⟨138, true, (53979/125000)⟩, ⟨349, true, (227889/500000)⟩, ⟨347, true, (184479/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨28, true, (365773/1000000)⟩, ⟨478, true, (162029/1000000)⟩, ⟨36, true, (127167/1000000)⟩, ⟨349, true, (227889/500000)⟩, ⟨347, true, (184479/500000)⟩, ⟨368, true, (12977/100000)⟩, ⟨145, false, (153/500)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 3, 6, 7, 15, 43, 49, 50, 51, 55, 56, 57, 60, 61, 62, 63, 64] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 30, [2, 14, 5], ⟨38, true, (349937/1000000)⟩⟩, ⟨.polynomial 39, [10, 2, 8], ⟨148, true, (348029/1000000)⟩⟩]
def state89 : List Endpoint := [⟨148, true, (348029/1000000)⟩, ⟨38, true, (349937/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-365773/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-349937/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-227889/500000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-348029/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-184479/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor23 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (365773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((365773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (349937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((349937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨349, true, (227889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((227889/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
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
  · have he := hb (⟨148, true, (348029/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((348029/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (184479/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((184479/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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

def terminalBox : Box := [((30759/200000),(572291/1000000)), ((129049/1000000),(572291/1000000)), ((536639/1000000),(869749/1000000)), ((269031/500000),(869749/1000000)), ((269031/500000),(869749/1000000)), ((269031/500000),(54653/62500)), ((437179/1000000),(763709/1000000)), ((7847/62500),(458197/1000000)), ((64517/500000),(562713/1000000)), ((430273/1000000),(780981/1000000)), ((732663/1000000),1), ((156247/1000000),(261699/500000)), ((129049/1000000),(552423/1000000)), ((732663/1000000),1)]

def box0 : Box := [((148441/1000000),(286783/500000)), ((25583/200000),(286783/500000)), ((264813/500000),(871017/1000000)), ((266411/500000),(17447/20000)), ((66573/125000),(17447/20000)), ((66573/125000),(875481/1000000)), ((104637/250000),(384419/500000)), ((124519/1000000),(461873/1000000)), ((125493/1000000),(113489/200000)), ((105343/250000),(391201/500000)), ((71783/100000),1), ((75663/500000),(263677/500000)), ((25583/200000),(557033/1000000)), ((714377/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(148441/1000000)⟩, ⟨1,1,true,(25583/200000)⟩, ⟨2,11,true,(75663/500000)⟩, ⟨3,12,true,(25583/200000)⟩, ⟨4,2,false,(871017/1000000)⟩, ⟨4,10,true,(71783/100000)⟩, ⟨5,12,false,(557033/1000000)⟩, ⟨6,3,true,(266411/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((148441/1000000),(286783/500000)), ((25583/200000),(286783/500000)), ((264813/500000),(871017/1000000)), ((21389/40000),(17447/20000)), ((66573/125000),(17447/20000)), ((66573/125000),(437537/500000)), ((104637/250000),(384419/500000)), ((125151/1000000),(18413/40000)), ((127987/1000000),(281877/500000)), ((105343/250000),(390863/500000)), ((71783/100000),1), ((75663/500000),(105041/200000)), ((25583/200000),(557033/1000000)), ((714377/1000000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(105041/200000)⟩, ⟨8,3,true,(21389/40000)⟩, ⟨9,5,false,(437537/500000)⟩, ⟨10,7,true,(125151/1000000)⟩, ⟨11,8,true,(127987/1000000)⟩, ⟨12,8,false,(281877/500000)⟩, ⟨13,9,false,(390863/500000)⟩, ⟨14,7,false,(18413/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((148441/1000000),(286783/500000)), ((128027/1000000),(286783/500000)), ((66573/125000),(871017/1000000)), ((21389/40000),(871017/1000000)), ((66573/125000),(871017/1000000)), ((21389/40000),(874849/1000000)), ((104637/250000),(766747/1000000)), ((125151/1000000),(18413/40000)), ((127987/1000000),(281877/500000)), ((105343/250000),(390863/500000)), ((71783/100000),1), ((75663/500000),(105041/200000)), ((128027/1000000),(557033/1000000)), ((714377/1000000),1)]
def cutGroup2 : List Cut := [⟨15,6,false,(766747/1000000)⟩, ⟨16,5,true,(21389/40000)⟩, ⟨17,2,true,(66573/125000)⟩, ⟨17,4,false,(871017/1000000)⟩, ⟨18,5,false,(874849/1000000)⟩, ⟨19,12,true,(128027/1000000)⟩, ⟨20,1,true,(128027/1000000)⟩, ⟨21,3,false,(871017/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((151903/1000000),(286457/500000)), ((128027/1000000),(286457/500000)), ((66573/125000),(871017/1000000)), ((21389/40000),(871017/1000000)), ((21389/40000),(871017/1000000)), ((21389/40000),(874849/1000000)), ((43067/100000),(766747/1000000)), ((125151/1000000),(18413/40000)), ((127987/1000000),(281877/500000)), ((426447/1000000),(390863/500000)), ((72631/100000),1), ((75663/500000),(105041/200000)), ((128027/1000000),(557033/1000000)), ((72631/100000),1)]
def cutGroup3 : List Cut := [⟨21,4,true,(21389/40000)⟩, ⟨22,1,false,(286457/500000)⟩, ⟨23,0,false,(286457/500000)⟩, ⟨24,6,true,(43067/100000)⟩, ⟨25,9,true,(426447/1000000)⟩, ⟨26,10,true,(72631/100000)⟩, ⟨26,13,true,(72631/100000)⟩, ⟨0,0,true,(151903/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((151903/1000000),(286457/500000)), ((402/3125),(286457/500000)), ((66573/125000),(217563/250000)), ((536639/1000000),(871017/1000000)), ((21389/40000),(871017/1000000)), ((21389/40000),(874849/1000000)), ((43067/100000),(766747/1000000)), ((125151/1000000),(18413/40000)), ((127987/1000000),(281877/500000)), ((426447/1000000),(390863/500000)), ((72631/100000),1), ((154243/1000000),(524037/1000000)), ((402/3125),(554349/1000000)), ((72631/100000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(402/3125)⟩, ⟨2,11,true,(154243/1000000)⟩, ⟨3,12,true,(402/3125)⟩, ⟨4,2,false,(217563/250000)⟩, ⟨5,12,false,(554349/1000000)⟩, ⟨6,3,true,(6691/12500)⟩, ⟨7,11,false,(524037/1000000)⟩, ⟨8,3,true,(536639/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((151903/1000000),(286457/500000)), ((402/3125),(286457/500000)), ((66573/125000),(217563/250000)), ((536639/1000000),(871017/1000000)), ((21389/40000),(871017/1000000)), ((536639/1000000),(874727/1000000)), ((43067/100000),(764803/1000000)), ((62701/500000),(91773/200000)), ((64331/500000),(112621/200000)), ((426447/1000000),(25/32)), ((72631/100000),1), ((154243/1000000),(524037/1000000)), ((402/3125),(554349/1000000)), ((72631/100000),1)]
def cutGroup5 : List Cut := [⟨9,5,false,(874727/1000000)⟩, ⟨10,7,true,(62701/500000)⟩, ⟨11,8,true,(64331/500000)⟩, ⟨12,8,false,(112621/200000)⟩, ⟨13,9,false,(25/32)⟩, ⟨14,7,false,(91773/200000)⟩, ⟨15,6,false,(764803/1000000)⟩, ⟨16,5,true,(536639/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((151903/1000000),(286457/500000)), ((32171/250000),(286269/500000)), ((21389/40000),(217563/250000)), ((536639/1000000),(217563/250000)), ((536639/1000000),(217563/250000)), ((536639/1000000),(437299/500000)), ((43067/100000),(764803/1000000)), ((62701/500000),(91773/200000)), ((64331/500000),(112621/200000)), ((426447/1000000),(25/32)), ((72631/100000),1), ((154243/1000000),(524037/1000000)), ((32171/250000),(554349/1000000)), ((72631/100000),1)]
def cutGroup6 : List Cut := [⟨17,2,true,(21389/40000)⟩, ⟨17,4,false,(217563/250000)⟩, ⟨18,5,false,(437299/500000)⟩, ⟨19,12,true,(32171/250000)⟩, ⟨20,1,true,(32171/250000)⟩, ⟨21,3,false,(217563/250000)⟩, ⟨21,4,true,(536639/1000000)⟩, ⟨22,1,false,(286269/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((30759/200000),(286269/500000)), ((64511/500000),(286269/500000)), ((21389/40000),(217563/250000)), ((536639/1000000),(217563/250000)), ((536639/1000000),(217563/250000)), ((536639/1000000),(437299/500000)), ((434297/1000000),(764803/1000000)), ((62701/500000),(91773/200000)), ((64331/500000),(112621/200000)), ((107139/250000),(25/32)), ((729863/1000000),1), ((156247/1000000),(524037/1000000)), ((32171/250000),(554349/1000000)), ((729863/1000000),1)]
def cutGroup7 : List Cut := [⟨23,0,false,(286269/500000)⟩, ⟨24,6,true,(434297/1000000)⟩, ⟨25,9,true,(107139/250000)⟩, ⟨26,10,true,(729863/1000000)⟩, ⟨26,13,true,(729863/1000000)⟩, ⟨0,0,true,(30759/200000)⟩, ⟨1,1,true,(64511/500000)⟩, ⟨2,11,true,(156247/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((30759/200000),(286269/500000)), ((64511/500000),(286269/500000)), ((21389/40000),(869749/1000000)), ((269031/500000),(217563/250000)), ((536639/1000000),(217563/250000)), ((536639/1000000),(874533/1000000)), ((434297/1000000),(764803/1000000)), ((7847/62500),(91773/200000)), ((64331/500000),(112621/200000)), ((107139/250000),(25/32)), ((729863/1000000),1), ((156247/1000000),(261699/500000)), ((64511/500000),(552423/1000000)), ((729863/1000000),1)]
def cutGroup8 : List Cut := [⟨3,12,true,(64511/500000)⟩, ⟨4,2,false,(869749/1000000)⟩, ⟨5,12,false,(552423/1000000)⟩, ⟨6,3,true,(268429/500000)⟩, ⟨7,11,false,(261699/500000)⟩, ⟨8,3,true,(269031/500000)⟩, ⟨9,5,false,(874533/1000000)⟩, ⟨10,7,true,(7847/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((30759/200000),(286269/500000)), ((64511/500000),(286269/500000)), ((536639/1000000),(869749/1000000)), ((269031/500000),(217563/250000)), ((536639/1000000),(869749/1000000)), ((269031/500000),(874533/1000000)), ((434297/1000000),(763709/1000000)), ((7847/62500),(458197/1000000)), ((64517/500000),(562713/1000000)), ((107139/250000),(780981/1000000)), ((729863/1000000),1), ((156247/1000000),(261699/500000)), ((64511/500000),(552423/1000000)), ((729863/1000000),1)]
def cutGroup9 : List Cut := [⟨11,8,true,(64517/500000)⟩, ⟨12,8,false,(562713/1000000)⟩, ⟨13,9,false,(780981/1000000)⟩, ⟨14,7,false,(458197/1000000)⟩, ⟨15,6,false,(763709/1000000)⟩, ⟨16,5,true,(269031/500000)⟩, ⟨17,2,true,(536639/1000000)⟩, ⟨17,4,false,(869749/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((30759/200000),(572291/1000000)), ((129049/1000000),(572291/1000000)), ((536639/1000000),(869749/1000000)), ((269031/500000),(869749/1000000)), ((269031/500000),(869749/1000000)), ((269031/500000),(54653/62500)), ((437179/1000000),(763709/1000000)), ((7847/62500),(458197/1000000)), ((64517/500000),(562713/1000000)), ((107139/250000),(780981/1000000)), ((729863/1000000),1), ((156247/1000000),(261699/500000)), ((129049/1000000),(552423/1000000)), ((729863/1000000),1)]
def cutGroup10 : List Cut := [⟨18,5,false,(54653/62500)⟩, ⟨19,12,true,(129049/1000000)⟩, ⟨20,1,true,(129049/1000000)⟩, ⟨21,3,false,(869749/1000000)⟩, ⟨21,4,true,(269031/500000)⟩, ⟨22,1,false,(572291/1000000)⟩, ⟨23,0,false,(572291/1000000)⟩, ⟨24,6,true,(437179/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,9,true,(430273/1000000)⟩, ⟨26,10,true,(732663/1000000)⟩, ⟨26,13,true,(732663/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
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
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact coordinate_bounds p hbox hs hstate89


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppp
