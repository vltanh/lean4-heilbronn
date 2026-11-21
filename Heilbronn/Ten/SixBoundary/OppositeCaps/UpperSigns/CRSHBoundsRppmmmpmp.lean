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

/-! The scalar contradiction of the CR/SH route BoundsRppmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (3,5,7) true, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht3 (by rfl)
  let tb14 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: tb11
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (3,9,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb16 := (Bracket.fact (3,9,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb17 := (Bracket.fact (8,1,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,1,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (6,2,9) false) :: (Bracket.fact (3,5,7) true) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyTrace_sound (steps := [(⟨3,0,5,7,9⟩, Bracket.fact (3,5,7) true), (⟨6,0,2,3,9⟩, Bracket.fact (6,2,9) false)]) ht18 (by decide +kernel)
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨128, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (4,5,1) true (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11991/25000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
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
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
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
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,7,9,5,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 73, 65], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [10, 53, 40], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [83, 67, 82, 75, 19], ⟨37, true, (173293/1000000)⟩⟩, ⟨.polynomial 3, [76, 67, 74, 68, 20], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [89, 64, 87, 67, 28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [0, 60, 66, 61, 11], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [0, 46, 65, 62, 19], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 7, [79, 48, 78, 49, 25], ⟨589, true, (54621/500000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (54621/500000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (173293/1000000)⟩, ⟨347, false, (138099/200000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 42, 61, 49, 11], ⟨359, true, (24821/200000)⟩⟩, ⟨.polynomial 9, [92, 65, 86, 4, 22], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [70, 39, 68, 49, 12], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [67, 45, 61, 54, 19], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [68, 41, 63, 51, 14], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [87, 5, 77, 55, 30], ⟨489, true, (108409/1000000)⟩⟩, ⟨.polynomial 14, [82, 6, 78, 48, 14], ⟨59, true, (108263/1000000)⟩⟩, ⟨.polynomial 15, [61, 0, 59, 88, 60, 87, 36], ⟨789, true, (137701/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (137701/1000000)⟩, ⟨59, true, (108263/1000000)⟩, ⟨489, true, (108409/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨359, true, (24821/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46, 10, 63, 76, 66, 75, 28], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 17, [77, 66, 57, 79, 76, 4, 15], ⟨126, true, (29447/200000)⟩⟩, ⟨.polynomial 18, [91, 62, 83, 9, 90, 63, 37], ⟨578, true, (18633/125000)⟩⟩, ⟨.polynomial 19, [50, 98, 85, 69, 88, 66, 23], ⟨16, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [59, 64, 49, 74, 58, 65, 25], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 21, [14, 48, 68, 59, 75, 52, 27], ⟨469, true, (59431/500000)⟩⟩, ⟨.polynomial 22, [94, 47, 14, 89, 7, 48, 37], ⟨567, true, (48357/500000)⟩⟩, ⟨.polynomial 23, [17, 55, 83, 72, 18, 60, 32], ⟨267, true, (96333/1000000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (96333/1000000)⟩, ⟨567, true, (48357/500000)⟩, ⟨469, true, (59431/500000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨578, true, (18633/125000)⟩, ⟨126, true, (29447/200000)⟩, ⟨136, true, (27513/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 52, 67, 69, 80, 57, 32], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 25, [46, 22, 98], ⟨357, false, (305101/500000)⟩⟩, ⟨.polynomial 26, [99, 43, 7], ⟨78, false, (634431/1000000)⟩⟩, ⟨.polynomial 27, [7, 93, 58], ⟨18, true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [21, 77, 65], ⟨347, true, (293961/1000000)⟩⟩, ⟨.polynomial 29, [22, 76, 7], ⟨349, true, (319823/1000000)⟩⟩, ⟨.polynomial 30, [13, 78, 61], ⟨138, true, (64713/200000)⟩⟩, ⟨.polynomial 31, [70, 10, 60], ⟨148, true, (298813/1000000)⟩⟩]
def state3 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨138, true, (64713/200000)⟩, ⟨349, true, (319823/1000000)⟩, ⟨347, true, (293961/1000000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨78, false, (634431/1000000)⟩, ⟨357, false, (305101/500000)⟩, ⟨479, true, (19969/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 13, 61], ⟨158, true, (41883/125000)⟩⟩, ⟨.polynomial 33, [79, 6], ⟨38, true, (105973/1000000)⟩⟩, ⟨.polynomial 34, [80, 8], ⟨358, true, (112581/1000000)⟩⟩, ⟨.polynomial 35, [6, 45], ⟨357, true, (77521/500000)⟩⟩, ⟨.polynomial 36, [30], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 37, [93], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [62, 97, 114, 120, 61, 56], ⟨56, false, (594303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [58, 84, 35, 36, 117, 96, 80], ⟨457, true, (117361/1000000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (117361/1000000)⟩, ⟨56, false, (594303/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨357, true, (77521/500000)⟩, ⟨358, true, (112581/1000000)⟩, ⟨38, true, (105973/1000000)⟩, ⟨158, true, (41883/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [59, 85, 36, 37, 112, 5, 32], ⟨578, true, (34889/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [59, 1, 114, 116, 65, 55], ⟨247, false, (118289/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 19, 109, 115, 110, 76, 72], ⟨179, true, (61053/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [60, 2, 108, 116, 124, 9], ⟨37, true, (174669/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [61, 3, 109, 117, 61], ⟨78, false, (12181/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [62, 4, 110, 118, 30, 109], ⟨79, true, (54049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [63, 5, 111, 119, 68, 56, 101], ⟨347, false, (313561/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [64, 6, 112, 120, 68, 12], ⟨357, false, (492549/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, false, (492549/1000000)⟩, ⟨347, false, (313561/500000)⟩, ⟨79, true, (54049/500000)⟩, ⟨78, false, (12181/20000)⟩, ⟨37, true, (174669/1000000)⟩, ⟨179, true, (61053/500000)⟩, ⟨247, false, (118289/200000)⟩, ⟨578, true, (34889/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨357, false, (492549/1000000)⟩, ⟨347, false, (313561/500000)⟩, ⟨79, true, (54049/500000)⟩, ⟨78, false, (12181/20000)⟩, ⟨37, true, (174669/1000000)⟩, ⟨179, true, (61053/500000)⟩, ⟨247, false, (118289/200000)⟩, ⟨578, true, (34889/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨357, true, (77521/500000)⟩, ⟨158, true, (41883/125000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (64713/200000)⟩, ⟨349, true, (319823/1000000)⟩, ⟨347, true, (293961/1000000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨267, true, (96333/1000000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨136, true, (27513/200000)⟩, ⟨789, true, (137701/1000000)⟩, ⟨59, true, (108263/1000000)⟩, ⟨489, true, (108409/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨359, true, (24821/200000)⟩, ⟨589, true, (54621/500000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨578, false, (100899/200000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17, 18, 19, 20, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 97, 101, 103, 104, 105, 107, 108, 109, 112, 113, 114, 115, 116, 118, 120, 121, 123, 124, 126, 129, 131, 132, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [48, 7, 82, 88, 51, 39], ⟨378, false, (30011/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [48, 60, 84, 20, 86, 47], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 61, 85, 21, 93, 71, 70], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [50, 62, 86, 22, 90, 14], ⟨568, true, (127097/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 60, 6, 88, 95, 1, 71], ⟨457, true, (124131/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 61, 7, 89, 92, 1, 35], ⟨578, true, (196077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 63, 89, 90, 87, 28], ⟨689, true, (63499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [52, 73, 27, 85, 50, 41], ⟨169, false, (249197/500000)⟩⟩]
def state6 : List Endpoint := [⟨169, false, (249197/500000)⟩, ⟨689, true, (63499/500000)⟩, ⟨578, true, (196077/1000000)⟩, ⟨457, true, (124131/1000000)⟩, ⟨568, true, (127097/1000000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (30011/62500)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [14, 72, 26, 86, 88, 83, 79], ⟨368, true, (122247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [50, 74, 34, 24, 104, 103, 102], ⟨27, true, (118501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 75, 35, 25, 39, 77, 71], ⟨579, true, (963/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [12, 75, 84, 42, 106, 105, 1], ⟨26, true, (124973/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [13, 76, 85, 43, 21, 91, 39], ⟨126, true, (39377/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 75, 38, 23, 88, 81, 25], ⟨478, true, (64703/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [13, 71, 5, 87, 42, 100, 30], ⟨16, true, (2713/20000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [14, 72, 6, 88, 29, 32, 39], ⟨469, true, (36027/250000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (36027/250000)⟩, ⟨16, true, (2713/20000)⟩, ⟨478, true, (64703/500000)⟩, ⟨126, true, (39377/200000)⟩, ⟨26, true, (124973/1000000)⟩, ⟨579, true, (963/10000)⟩, ⟨27, true, (118501/1000000)⟩, ⟨368, true, (122247/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 73, 7, 89, 55, 49], ⟨568, false, (403317/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [52, 75, 3, 82, 93, 30], ⟨137, true, (125677/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [10, 74, 23, 78, 30, 81, 42], ⟨478, true, (134279/1000000)⟩⟩, ⟨.polynomial 38, [7, 109, 97], ⟨24, true, (310973/1000000)⟩⟩, ⟨.polynomial 39, [24, 22, 90], ⟨39, true, (375767/1000000)⟩⟩, ⟨.polynomial 40, [110, 109, 16], ⟨45, true, (310131/1000000)⟩⟩, ⟨.polynomial 0, [70, 110, 16], ⟨78, false, (293709/500000)⟩⟩, ⟨.polynomial 41, [8, 106, 82], ⟨18, true, (6433/20000)⟩⟩]
def state8 : List Endpoint := [⟨18, true, (6433/20000)⟩, ⟨78, false, (293709/500000)⟩, ⟨45, true, (310131/1000000)⟩, ⟨39, true, (375767/1000000)⟩, ⟨24, true, (310973/1000000)⟩, ⟨478, true, (134279/1000000)⟩, ⟨137, true, (125677/1000000)⟩, ⟨568, false, (403317/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨18, true, (6433/20000)⟩, ⟨78, false, (293709/500000)⟩, ⟨45, true, (310131/1000000)⟩, ⟨39, true, (375767/1000000)⟩, ⟨24, true, (310973/1000000)⟩, ⟨478, true, (134279/1000000)⟩, ⟨137, true, (125677/1000000)⟩, ⟨568, false, (403317/1000000)⟩, ⟨469, true, (36027/250000)⟩, ⟨126, true, (39377/200000)⟩, ⟨26, true, (124973/1000000)⟩, ⟨579, true, (963/10000)⟩, ⟨368, true, (122247/1000000)⟩, ⟨689, true, (63499/500000)⟩, ⟨578, true, (196077/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492549/1000000)⟩, ⟨79, true, (54049/500000)⟩, ⟨179, true, (61053/500000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (77521/500000)⟩, ⟨347, true, (293961/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨789, true, (137701/1000000)⟩, ⟨59, true, (108263/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 17, 18, 22, 24, 26, 29, 30, 32, 34, 39, 45, 46, 47, 50, 55, 56, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [38, 67, 9], ⟨146, false, (58661/100000)⟩⟩, ⟨.polynomial 43, [28, 62, 9], ⟨349, true, (345069/1000000)⟩⟩, ⟨.polynomial 44, [8, 62, 20], ⟨139, true, (340783/1000000)⟩⟩, ⟨.polynomial 45, [65, 15, 52], ⟨378, true, (308247/1000000)⟩⟩, ⟨.polynomial 46, [16, 65, 17], ⟨389, true, (68449/200000)⟩⟩, ⟨.polynomial 47, [61, 10, 55], ⟨148, true, (320279/1000000)⟩⟩, ⟨.polynomial 48, [60, 20, 56], ⟨158, true, (382077/1000000)⟩⟩, ⟨.polynomial 49, [59, 25, 55], ⟨169, true, (154053/500000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (154053/500000)⟩, ⟨158, true, (382077/1000000)⟩, ⟨148, true, (320279/1000000)⟩, ⟨389, true, (68449/200000)⟩, ⟨378, true, (308247/1000000)⟩, ⟨139, true, (340783/1000000)⟩, ⟨349, true, (345069/1000000)⟩, ⟨146, false, (58661/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [58, 26, 32], ⟨189, true, (352807/1000000)⟩⟩, ⟨.polynomial 51, [84, 82, 34, 9, 48], ⟨15, true, (56683/500000)⟩⟩, ⟨.polynomial 4, [91, 78, 90, 38, 57], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 5, [0, 75, 80, 76, 43], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 6, [0, 69, 79, 77, 50], ⟨346, true, (108047/1000000)⟩⟩, ⟨.polynomial 52, [72, 39, 71, 7, 33], ⟨489, true, (131667/1000000)⟩⟩, ⟨.polynomial 53, [16, 67, 4, 72, 34], ⟨59, true, (128709/1000000)⟩⟩, ⟨.polynomial 8, [81, 68, 78, 73, 35], ⟨359, true, (194529/1000000)⟩⟩]
def state10 : List Endpoint := [⟨359, true, (194529/1000000)⟩, ⟨59, true, (128709/1000000)⟩, ⟨489, true, (131667/1000000)⟩, ⟨346, true, (108047/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨15, true, (56683/500000)⟩, ⟨189, true, (352807/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [75, 69, 74, 9, 36], ⟨589, true, (72193/500000)⟩⟩, ⟨.polynomial 55, [85, 69, 26, 73, 16], ⟨127, true, (141239/1000000)⟩⟩, ⟨.polynomial 56, [83, 70, 41, 74, 17], ⟨137, true, (65917/500000)⟩⟩, ⟨.polynomial 57, [94, 68, 91, 33, 20], ⟨568, true, (35229/250000)⟩⟩, ⟨.polynomial 58, [42, 5, 80, 22, 18, 96, 64], ⟨479, true, (56343/500000)⟩⟩, ⟨.polynomial 15, [17, 6, 16, 97, 81, 96, 65], ⟨789, true, (77607/500000)⟩⟩, ⟨.polynomial 16, [14, 10, 83, 90, 19, 89, 59], ⟨136, true, (36949/250000)⟩⟩, ⟨.polynomial 19, [74, 26, 95, 20, 23, 84, 53], ⟨16, true, (139931/1000000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (139931/1000000)⟩, ⟨136, true, (36949/250000)⟩, ⟨789, true, (77607/500000)⟩, ⟨479, true, (56343/500000)⟩, ⟨568, true, (35229/250000)⟩, ⟨137, true, (65917/500000)⟩, ⟨127, true, (141239/1000000)⟩, ⟨589, true, (72193/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [73, 27, 95, 85, 96, 84, 54], ⟨67, true, (20157/200000)⟩⟩, ⟨.polynomial 20, [81, 20, 75, 23, 19, 85, 56], ⟨478, true, (67903/500000)⟩⟩, ⟨.polynomial 60, [26, 37, 17, 102, 99, 40, 65], ⟨157, true, (46789/500000)⟩⟩, ⟨.polynomial 61, [14, 77, 89, 21, 49, 78, 59], ⟨467, true, (97351/1000000)⟩⟩, ⟨.polynomial 21, [15, 19, 89, 22, 26, 79, 60], ⟨469, true, (144923/1000000)⟩⟩, ⟨.polynomial 22, [104, 77, 12, 4, 14, 78, 68], ⟨567, true, (20779/200000)⟩⟩, ⟨.polynomial 23, [18, 82, 98, 92, 19, 2, 64], ⟨267, true, (9711/100000)⟩⟩, ⟨.polynomial 62, [110, 80, 52, 103, 107, 43, 38], ⟨37, true, (7293/40000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (7293/40000)⟩, ⟨267, true, (9711/100000)⟩, ⟨567, true, (20779/200000)⟩, ⟨469, true, (144923/1000000)⟩, ⟨467, true, (97351/1000000)⟩, ⟨157, true, (46789/500000)⟩, ⟨478, true, (67903/500000)⟩, ⟨67, true, (20157/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, true, (7293/40000)⟩, ⟨267, true, (9711/100000)⟩, ⟨567, true, (20779/200000)⟩, ⟨469, true, (144923/1000000)⟩, ⟨467, true, (97351/1000000)⟩, ⟨157, true, (46789/500000)⟩, ⟨478, true, (67903/500000)⟩, ⟨67, true, (20157/200000)⟩, ⟨16, true, (139931/1000000)⟩, ⟨136, true, (36949/250000)⟩, ⟨789, true, (77607/500000)⟩, ⟨479, true, (56343/500000)⟩, ⟨568, true, (35229/250000)⟩, ⟨137, true, (65917/500000)⟩, ⟨127, true, (141239/1000000)⟩, ⟨589, true, (72193/500000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨59, true, (128709/1000000)⟩, ⟨489, true, (131667/1000000)⟩, ⟨346, true, (108047/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨15, true, (56683/500000)⟩, ⟨169, true, (154053/500000)⟩, ⟨378, true, (308247/1000000)⟩, ⟨146, false, (58661/100000)⟩, ⟨45, true, (310131/1000000)⟩, ⟨24, true, (310973/1000000)⟩, ⟨126, true, (39377/200000)⟩, ⟨26, true, (124973/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492549/1000000)⟩, ⟨79, true, (54049/500000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 28, 31, 34, 36, 41, 42, 47, 48, 49, 51, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [8, 72, 56], ⟨18, true, (325931/1000000)⟩⟩, ⟨.polynomial 63, [8, 73, 55], ⟨78, true, (57357/200000)⟩⟩, ⟨.polynomial 28, [21, 67, 6], ⟨347, true, (149199/500000)⟩⟩, ⟨.polynomial 29, [22, 67, 6], ⟨349, true, (34597/100000)⟩⟩, ⟨.polynomial 64, [64, 8, 61], ⟨146, true, (283351/1000000)⟩⟩, ⟨.polynomial 31, [65, 11, 60], ⟨148, true, (160903/500000)⟩⟩, ⟨.polynomial 34, [29, 36], ⟨358, true, (159833/1000000)⟩⟩, ⟨.polynomial 65, [30, 45], ⟨357, true, (161629/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (161629/1000000)⟩, ⟨358, true, (159833/1000000)⟩, ⟨148, true, (160903/500000)⟩, ⟨146, true, (283351/1000000)⟩, ⟨349, true, (34597/100000)⟩, ⟨347, true, (149199/500000)⟩, ⟨78, true, (57357/200000)⟩, ⟨18, true, (325931/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [30, 32], ⟨149, true, (131431/1000000)⟩⟩, ⟨.polynomial 36, [29], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 67, [31], ⟨13, true, (56683/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 79, 89, 39, 62, 57], ⟨56, false, (18543/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [59, 75, 43, 12, 87, 5, 27], ⟨578, true, (103637/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 15, 20, 89, 86, 71, 35], ⟨179, true, (126713/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [59, 1, 12, 90, 59], ⟨78, false, (576221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [60, 2, 13, 91, 32, 86], ⟨79, true, (115749/1000000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (115749/1000000)⟩, ⟨78, false, (576221/1000000)⟩, ⟨179, true, (126713/1000000)⟩, ⟨578, true, (103637/500000)⟩, ⟨56, false, (18543/31250)⟩, ⟨13, true, (56683/500000)⟩, ⟨123, true, (21621/200000)⟩, ⟨149, true, (131431/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [61, 3, 14, 92, 66, 56, 82], ⟨347, false, (623961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [62, 4, 15, 93, 65, 55], ⟨378, false, (479479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [63, 5, 16, 94, 63], ⟨578, false, (49671/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [48, 72, 3, 26, 94, 31, 34], ⟨578, true, (220771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [5, 74, 92, 27, 91, 30], ⟨689, true, (6853/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 31, 5, 19, 46, 83, 82], ⟨457, true, (2629/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [65, 17, 49, 90, 42, 89], ⟨346, true, (13573/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [66, 18, 50, 91, 64, 57], ⟨169, false, (492959/1000000)⟩⟩]
def state15 : List Endpoint := [⟨169, false, (492959/1000000)⟩, ⟨346, true, (13573/125000)⟩, ⟨457, true, (2629/20000)⟩, ⟨689, true, (6853/50000)⟩, ⟨578, true, (220771/1000000)⟩, ⟨578, false, (49671/100000)⟩, ⟨378, false, (479479/1000000)⟩, ⟨347, false, (623961/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [56, 28, 25, 92, 94, 90, 47], ⟨368, true, (25369/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [64, 85, 38, 22, 106, 51, 105], ⟨27, true, (25157/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 86, 39, 23, 42, 87, 84], ⟨579, true, (25943/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [10, 31, 92, 4, 108, 53, 1], ⟨26, true, (131193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 32, 93, 5, 18, 97, 42], ⟨126, true, (201197/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [11, 83, 4, 94, 18, 103, 28], ⟨16, true, (142129/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [12, 84, 5, 95, 26, 41, 48], ⟨469, true, (32323/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 85, 6, 96, 69, 12], ⟨568, false, (79681/200000)⟩⟩]
def state16 : List Endpoint := [⟨568, false, (79681/200000)⟩, ⟨469, true, (32323/200000)⟩, ⟨16, true, (142129/1000000)⟩, ⟨126, true, (201197/1000000)⟩, ⟨26, true, (131193/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨27, true, (25157/200000)⟩, ⟨368, true, (25369/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨568, false, (79681/200000)⟩, ⟨469, true, (32323/200000)⟩, ⟨16, true, (142129/1000000)⟩, ⟨126, true, (201197/1000000)⟩, ⟨26, true, (131193/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨368, true, (25369/200000)⟩, ⟨169, false, (492959/1000000)⟩, ⟨346, true, (13573/125000)⟩, ⟨457, true, (2629/20000)⟩, ⟨689, true, (6853/50000)⟩, ⟨578, true, (220771/1000000)⟩, ⟨79, true, (115749/1000000)⟩, ⟨179, true, (126713/1000000)⟩, ⟨149, true, (131431/1000000)⟩, ⟨357, true, (161629/1000000)⟩, ⟨148, true, (160903/500000)⟩, ⟨146, true, (283351/1000000)⟩, ⟨78, true, (57357/200000)⟩, ⟨37, true, (7293/40000)⟩, ⟨467, true, (97351/1000000)⟩, ⟨157, true, (46789/500000)⟩, ⟨136, true, (36949/250000)⟩, ⟨789, true, (77607/500000)⟩, ⟨59, true, (128709/1000000)⟩, ⟨489, true, (131667/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨146, false, (58661/100000)⟩, ⟨24, true, (310973/1000000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 16, 18, 23, 24, 26, 27, 30, 32, 36, 37, 41, 42, 49, 50, 52, 56, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 53, 20, 56, 28, 76, 4], ⟨27, true, (33403/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [28, 54, 21, 57, 64, 23], ⟨137, true, (8341/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [9, 51, 15, 55, 18, 57, 27], ⟨478, true, (7173/50000)⟩⟩, ⟨.polynomial 38, [7, 77, 67], ⟨24, true, (317193/1000000)⟩⟩, ⟨.polynomial 39, [23, 16, 63], ⟨39, true, (195537/500000)⟩⟩, ⟨.polynomial 40, [78, 77, 14], ⟨45, true, (6349/20000)⟩⟩, ⟨.polynomial 0, [48, 78, 17], ⟨78, false, (140681/250000)⟩⟩, ⟨.polynomial 41, [9, 75, 59], ⟨18, true, (328129/1000000)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (328129/1000000)⟩, ⟨78, false, (140681/250000)⟩, ⟨45, true, (6349/20000)⟩, ⟨39, true, (195537/500000)⟩, ⟨24, true, (317193/1000000)⟩, ⟨478, true, (7173/50000)⟩, ⟨137, true, (8341/62500)⟩, ⟨27, true, (33403/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [48, 72, 11], ⟨146, false, (291149/500000)⟩⟩, ⟨.polynomial 68, [17, 70, 29], ⟨347, true, (59787/200000)⟩⟩, ⟨.polynomial 43, [18, 70, 11], ⟨349, true, (363199/1000000)⟩⟩, ⟨.polynomial 69, [33, 17, 63], ⟨138, true, (367641/1000000)⟩⟩, ⟨.polynomial 44, [10, 71, 25], ⟨139, true, (353169/1000000)⟩⟩, ⟨.polynomial 45, [74, 19, 63], ⟨378, true, (62569/200000)⟩⟩, ⟨.polynomial 46, [20, 74, 24], ⟨389, true, (71381/200000)⟩⟩, ⟨.polynomial 47, [71, 12, 66], ⟨148, true, (16473/50000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (16473/50000)⟩, ⟨389, true, (71381/200000)⟩, ⟨378, true, (62569/200000)⟩, ⟨139, true, (353169/1000000)⟩, ⟨138, true, (367641/1000000)⟩, ⟨349, true, (363199/1000000)⟩, ⟨347, true, (59787/200000)⟩, ⟨146, false, (291149/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [37, 27, 67], ⟨158, true, (407349/1000000)⟩⟩, ⟨.polynomial 49, [70, 30, 66], ⟨169, true, (312713/1000000)⟩⟩, ⟨.polynomial 50, [69, 31, 41], ⟨189, true, (374927/1000000)⟩⟩, ⟨.polynomial 51, [90, 88, 43, 11, 60], ⟨15, true, (6091/50000)⟩⟩, ⟨.polynomial 4, [97, 85, 96, 46, 68], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 5, [0, 83, 87, 84, 55], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 6, [0, 39, 86, 85, 62], ⟨346, true, (54293/500000)⟩⟩, ⟨.polynomial 52, [81, 37, 80, 7, 53], ⟨489, true, (70037/500000)⟩⟩]
def state19 : List Endpoint := [⟨489, true, (70037/500000)⟩, ⟨346, true, (54293/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨15, true, (6091/50000)⟩, ⟨189, true, (374927/1000000)⟩, ⟨169, true, (312713/1000000)⟩, ⟨158, true, (407349/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [18, 78, 4, 81, 54], ⟨59, true, (133503/1000000)⟩⟩, ⟨.polynomial 54, [83, 79, 82, 8, 55], ⟨589, true, (76033/500000)⟩⟩, ⟨.polynomial 55, [91, 79, 29, 82, 17], ⟨127, true, (142973/1000000)⟩⟩, ⟨.polynomial 57, [98, 77, 95, 38, 20], ⟨568, true, (151181/1000000)⟩⟩, ⟨.polynomial 70, [96, 51, 95, 78, 21], ⟨689, true, (140347/1000000)⟩⟩, ⟨.polynomial 58, [19, 4, 88, 23, 18, 101, 74], ⟨479, true, (14719/125000)⟩⟩, ⟨.polynomial 71, [81, 105, 16, 10, 18, 102, 72], ⟨137, true, (34241/250000)⟩⟩, ⟨.polynomial 15, [17, 6, 16, 103, 90, 102, 76], ⟨789, true, (39789/250000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (39789/250000)⟩, ⟨137, true, (34241/250000)⟩, ⟨479, true, (14719/125000)⟩, ⟨689, true, (140347/1000000)⟩, ⟨568, true, (151181/1000000)⟩, ⟨127, true, (142973/1000000)⟩, ⟨589, true, (76033/500000)⟩, ⟨59, true, (133503/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [14, 10, 92, 97, 19, 96, 71], ⟨136, true, (1871/12500)⟩⟩, ⟨.polynomial 19, [85, 28, 101, 20, 25, 93, 65], ⟨16, true, (144537/1000000)⟩⟩, ⟨.polynomial 59, [84, 29, 52, 94, 102, 93, 66], ⟨67, true, (51949/500000)⟩⟩, ⟨.polynomial 72, [52, 94, 88, 24, 91, 95, 68], ⟨467, true, (49839/500000)⟩⟩, ⟨.polynomial 60, [28, 41, 17, 108, 105, 47, 77], ⟨157, true, (51027/500000)⟩⟩, ⟨.polynomial 22, [108, 86, 11, 2, 12, 87, 78], ⟨567, true, (105827/1000000)⟩⟩, ⟨.polynomial 23, [16, 91, 103, 99, 17, 2, 74], ⟨267, true, (48701/500000)⟩⟩, ⟨.polynomial 62, [114, 89, 54, 107, 111, 45, 39], ⟨37, true, (11699/62500)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (11699/62500)⟩, ⟨267, true, (48701/500000)⟩, ⟨567, true, (105827/1000000)⟩, ⟨157, true, (51027/500000)⟩, ⟨467, true, (49839/500000)⟩, ⟨67, true, (51949/500000)⟩, ⟨16, true, (144537/1000000)⟩, ⟨136, true, (1871/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨37, true, (11699/62500)⟩, ⟨267, true, (48701/500000)⟩, ⟨567, true, (105827/1000000)⟩, ⟨157, true, (51027/500000)⟩, ⟨467, true, (49839/500000)⟩, ⟨67, true, (51949/500000)⟩, ⟨16, true, (144537/1000000)⟩, ⟨136, true, (1871/12500)⟩, ⟨789, true, (39789/250000)⟩, ⟨137, true, (34241/250000)⟩, ⟨479, true, (14719/125000)⟩, ⟨689, true, (140347/1000000)⟩, ⟨568, true, (151181/1000000)⟩, ⟨127, true, (142973/1000000)⟩, ⟨589, true, (76033/500000)⟩, ⟨59, true, (133503/1000000)⟩, ⟨489, true, (70037/500000)⟩, ⟨346, true, (54293/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨15, true, (6091/50000)⟩, ⟨169, true, (312713/1000000)⟩, ⟨148, true, (16473/50000)⟩, ⟨378, true, (62569/200000)⟩, ⟨146, false, (291149/500000)⟩, ⟨78, false, (140681/250000)⟩, ⟨45, true, (6349/20000)⟩, ⟨24, true, (317193/1000000)⟩, ⟨27, true, (33403/250000)⟩, ⟨469, true, (32323/200000)⟩, ⟨126, true, (201197/1000000)⟩, ⟨26, true, (131193/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨578, true, (220771/1000000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 26, 31, 33, 34, 36, 39, 41, 43, 44, 45, 51, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [6, 71, 55], ⟨18, true, (330537/1000000)⟩⟩, ⟨.polynomial 63, [6, 72, 54], ⟨78, true, (144949/500000)⟩⟩, ⟨.polynomial 73, [73, 46, 13], ⟨69, false, (160787/250000)⟩⟩, ⟨.polynomial 29, [20, 66, 31], ⟨349, true, (363201/1000000)⟩⟩, ⟨.polynomial 64, [63, 8, 60], ⟨146, true, (142839/500000)⟩⟩, ⟨.polynomial 65, [27, 43], ⟨357, true, (4101/25000)⟩⟩, ⟨.polynomial 66, [26, 29], ⟨149, true, (67357/500000)⟩⟩, ⟨.polynomial 36, [25], ⟨123, true, (10811/100000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (10811/100000)⟩, ⟨149, true, (67357/500000)⟩, ⟨357, true, (4101/25000)⟩, ⟨146, true, (142839/500000)⟩, ⟨349, true, (363201/1000000)⟩, ⟨69, false, (160787/250000)⟩, ⟨78, true, (144949/500000)⟩, ⟨18, true, (330537/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [27], ⟨13, true, (6091/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [60, 76, 86, 39, 59, 55], ⟨56, false, (118639/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 12, 15, 85, 82, 67, 30], ⟨179, true, (63723/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [56, 43, 9, 86, 26, 81], ⟨79, true, (3681/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [57, 44, 10, 87, 61, 52, 77], ⟨347, false, (622697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 45, 11, 88, 60, 51], ⟨378, false, (599/1250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [59, 46, 12, 89, 59], ⟨578, false, (493597/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 67, 3, 20, 89, 27, 29], ⟨578, true, (28727/125000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (28727/125000)⟩, ⟨578, false, (493597/1000000)⟩, ⟨378, false, (599/1250)⟩, ⟨347, false, (622697/1000000)⟩, ⟨79, true, (3681/31250)⟩, ⟨179, true, (63723/500000)⟩, ⟨56, false, (118639/200000)⟩, ⟨13, true, (6091/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [40, 69, 87, 21, 86, 24], ⟨689, true, (70499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 25, 5, 15, 42, 78, 77], ⟨457, true, (33439/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 13, 47, 85, 36, 84], ⟨346, true, (108873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [62, 14, 48, 86, 60, 54], ⟨169, false, (492487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [53, 24, 21, 87, 89, 85, 42], ⟨368, true, (7973/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 25, 85, 2, 101, 47, 48], ⟨26, true, (133583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 26, 86, 3, 14, 90, 35], ⟨126, true, (50427/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [9, 76, 2, 87, 14, 96, 22], ⟨16, true, (36173/250000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (36173/250000)⟩, ⟨126, true, (50427/250000)⟩, ⟨26, true, (133583/1000000)⟩, ⟨368, true, (7973/62500)⟩, ⟨169, false, (492487/1000000)⟩, ⟨346, true, (108873/1000000)⟩, ⟨457, true, (33439/250000)⟩, ⟨689, true, (70499/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [10, 77, 3, 88, 20, 34, 40], ⟨469, true, (169719/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 78, 4, 89, 63, 10], ⟨568, false, (396443/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [49, 82, 30, 85, 52, 105, 4], ⟨27, true, (135287/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 79, 16, 83, 48, 85, 43], ⟨478, true, (146541/1000000)⟩⟩, ⟨.polynomial 38, [6, 105, 95], ⟨24, true, (319583/1000000)⟩⟩, ⟨.polynomial 39, [29, 17, 91], ⟨39, true, (49747/125000)⟩⟩, ⟨.polynomial 40, [106, 105, 12], ⟨45, true, (79939/250000)⟩⟩, ⟨.polynomial 0, [76, 106, 15], ⟨78, false, (553679/1000000)⟩⟩]
def state25 : List Endpoint := [⟨78, false, (553679/1000000)⟩, ⟨45, true, (79939/250000)⟩, ⟨39, true, (49747/125000)⟩, ⟨24, true, (319583/1000000)⟩, ⟨478, true, (146541/1000000)⟩, ⟨27, true, (135287/1000000)⟩, ⟨568, false, (396443/1000000)⟩, ⟨469, true, (169719/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨78, false, (553679/1000000)⟩, ⟨45, true, (79939/250000)⟩, ⟨39, true, (49747/125000)⟩, ⟨24, true, (319583/1000000)⟩, ⟨478, true, (146541/1000000)⟩, ⟨27, true, (135287/1000000)⟩, ⟨568, false, (396443/1000000)⟩, ⟨469, true, (169719/1000000)⟩, ⟨16, true, (36173/250000)⟩, ⟨126, true, (50427/250000)⟩, ⟨26, true, (133583/1000000)⟩, ⟨368, true, (7973/62500)⟩, ⟨346, true, (108873/1000000)⟩, ⟨689, true, (70499/500000)⟩, ⟨578, true, (28727/125000)⟩, ⟨179, true, (63723/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨149, true, (67357/500000)⟩, ⟨357, true, (4101/25000)⟩, ⟨146, true, (142839/500000)⟩, ⟨78, true, (144949/500000)⟩, ⟨157, true, (51027/500000)⟩, ⟨467, true, (49839/500000)⟩, ⟨136, true, (1871/12500)⟩, ⟨789, true, (39789/250000)⟩, ⟨137, true, (34241/250000)⟩, ⟨59, true, (133503/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 21, 24, 25, 26, 27, 30, 35, 36, 39, 40, 41, 47, 50, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [8, 67, 51], ⟨18, true, (82673/250000)⟩⟩, ⟨.polynomial 42, [40, 64, 10], ⟨146, false, (581787/1000000)⟩⟩, ⟨.polynomial 68, [14, 62, 24], ⟨347, true, (301551/1000000)⟩⟩, ⟨.polynomial 43, [15, 62, 10], ⟨349, true, (46449/125000)⟩⟩, ⟨.polynomial 69, [27, 15, 55], ⟨138, true, (46281/125000)⟩⟩, ⟨.polynomial 44, [30, 63, 20], ⟨139, true, (35741/100000)⟩⟩, ⟨.polynomial 45, [66, 17, 55], ⟨378, true, (9799/31250)⟩⟩, ⟨.polynomial 46, [18, 66, 20], ⟨389, true, (180783/500000)⟩⟩]
def state26 : List Endpoint := [⟨389, true, (180783/500000)⟩, ⟨378, true, (9799/31250)⟩, ⟨139, true, (35741/100000)⟩, ⟨138, true, (46281/125000)⟩, ⟨349, true, (46449/125000)⟩, ⟨347, true, (301551/1000000)⟩, ⟨146, false, (581787/1000000)⟩, ⟨18, true, (82673/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [63, 12, 58], ⟨148, true, (332541/1000000)⟩⟩, ⟨.polynomial 48, [30, 23, 59], ⟨158, true, (42487/100000)⟩⟩, ⟨.polynomial 49, [62, 25, 58], ⟨169, true, (156723/500000)⟩⟩, ⟨.polynomial 50, [61, 26, 35], ⟨189, true, (189801/500000)⟩⟩, ⟨.polynomial 51, [81, 80, 38, 11, 52], ⟨15, true, (24801/200000)⟩⟩, ⟨.polynomial 52, [70, 30, 69, 4, 43], ⟨489, true, (17751/125000)⟩⟩, ⟨.polynomial 53, [15, 67, 1, 70, 44], ⟨59, true, (33717/250000)⟩⟩, ⟨.polynomial 54, [72, 68, 71, 5, 45], ⟨589, true, (157391/1000000)⟩⟩]
def state27 : List Endpoint := [⟨589, true, (157391/1000000)⟩, ⟨59, true, (33717/250000)⟩, ⟨489, true, (17751/125000)⟩, ⟨15, true, (24801/200000)⟩, ⟨189, true, (189801/500000)⟩, ⟨169, true, (156723/500000)⟩, ⟨158, true, (42487/100000)⟩, ⟨148, true, (332541/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [80, 68, 25, 71, 14], ⟨127, true, (7159/50000)⟩⟩, ⟨.polynomial 57, [86, 66, 84, 31, 17], ⟨568, true, (15517/100000)⟩⟩, ⟨.polynomial 70, [85, 42, 84, 67, 18], ⟨689, true, (71651/500000)⟩⟩, ⟨.polynomial 58, [16, 4, 77, 20, 15, 89, 63], ⟨479, true, (23951/200000)⟩⟩, ⟨.polynomial 71, [70, 93, 13, 7, 15, 90, 61], ⟨137, true, (138123/1000000)⟩⟩, ⟨.polynomial 15, [14, 6, 13, 91, 79, 90, 65], ⟨789, true, (160249/1000000)⟩⟩, ⟨.polynomial 16, [11, 49, 81, 86, 16, 85, 60], ⟨136, true, (7511/50000)⟩⟩, ⟨.polynomial 19, [74, 25, 90, 17, 22, 82, 55], ⟨16, true, (9149/62500)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (9149/62500)⟩, ⟨136, true, (7511/50000)⟩, ⟨789, true, (160249/1000000)⟩, ⟨137, true, (138123/1000000)⟩, ⟨479, true, (23951/200000)⟩, ⟨689, true, (71651/500000)⟩, ⟨568, true, (15517/100000)⟩, ⟨127, true, (7159/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 59, [73, 26, 44, 83, 91, 82, 56], ⟨67, true, (3289/31250)⟩⟩, ⟨.polynomial 72, [44, 83, 77, 21, 80, 84, 58], ⟨467, true, (101123/1000000)⟩⟩, ⟨.polynomial 60, [25, 54, 14, 96, 94, 40, 66], ⟨157, true, (51907/500000)⟩⟩, ⟨.polynomial 22, [96, 75, 11, 2, 12, 76, 67], ⟨567, true, (21369/200000)⟩⟩, ⟨.polynomial 23, [55, 80, 92, 88, 44, 2, 63], ⟨267, true, (4879/50000)⟩⟩, ⟨.polynomial 62, [102, 78, 47, 96, 99, 40, 35], ⟨37, true, (94423/500000)⟩⟩, ⟨.polynomial 27, [6, 97, 81], ⟨18, true, (10387/31250)⟩⟩, ⟨.polynomial 63, [6, 98, 80], ⟨78, true, (18203/62500)⟩⟩]
def state29 : List Endpoint := [⟨78, true, (18203/62500)⟩, ⟨18, true, (10387/31250)⟩, ⟨37, true, (94423/500000)⟩, ⟨267, true, (4879/50000)⟩, ⟨567, true, (21369/200000)⟩, ⟨157, true, (51907/500000)⟩, ⟨467, true, (101123/1000000)⟩, ⟨67, true, (3289/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 73, [99, 72, 13], ⟨69, false, (640193/1000000)⟩⟩, ⟨.polynomial 64, [88, 7, 85], ⟨146, true, (287123/1000000)⟩⟩, ⟨.polynomial 65, [27, 68], ⟨357, true, (164419/1000000)⟩⟩, ⟨.polynomial 66, [24, 33], ⟨149, true, (135187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [83, 99, 108, 46, 82, 78], ⟨56, false, (296563/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 9, 12, 107, 105, 90, 26], ⟨179, true, (25513/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [79, 52, 6, 108, 23, 104], ⟨79, true, (118451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [80, 53, 7, 109, 84, 75, 100], ⟨347, false, (622149/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, false, (622149/1000000)⟩, ⟨79, true, (118451/1000000)⟩, ⟨179, true, (25513/200000)⟩, ⟨56, false, (296563/500000)⟩, ⟨149, true, (135187/1000000)⟩, ⟨357, true, (164419/1000000)⟩, ⟨146, true, (287123/1000000)⟩, ⟨69, false, (640193/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨347, false, (622149/1000000)⟩, ⟨79, true, (118451/1000000)⟩, ⟨179, true, (25513/200000)⟩, ⟨149, true, (135187/1000000)⟩, ⟨357, true, (164419/1000000)⟩, ⟨146, true, (287123/1000000)⟩, ⟨69, false, (640193/1000000)⟩, ⟨78, true, (18203/62500)⟩, ⟨18, true, (10387/31250)⟩, ⟨37, true, (94423/500000)⟩, ⟨267, true, (4879/50000)⟩, ⟨157, true, (51907/500000)⟩, ⟨467, true, (101123/1000000)⟩, ⟨67, true, (3289/31250)⟩, ⟨136, true, (7511/50000)⟩, ⟨789, true, (160249/1000000)⟩, ⟨137, true, (138123/1000000)⟩, ⟨479, true, (23951/200000)⟩, ⟨568, true, (15517/100000)⟩, ⟨127, true, (7159/50000)⟩, ⟨589, true, (157391/1000000)⟩, ⟨59, true, (33717/250000)⟩, ⟨489, true, (17751/125000)⟩, ⟨148, true, (332541/1000000)⟩, ⟨378, true, (9799/31250)⟩, ⟨349, true, (46449/125000)⟩, ⟨146, false, (581787/1000000)⟩, ⟨78, false, (553679/1000000)⟩, ⟨45, true, (79939/250000)⟩, ⟨24, true, (319583/1000000)⟩, ⟨27, true, (135287/1000000)⟩, ⟨126, true, (50427/250000)⟩, ⟨578, true, (28727/125000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 31, 33, 36, 38, 40, 41, 43, 45, 49, 54, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [48, 32, 7, 77, 50, 41], ⟨378, false, (479079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [49, 33, 8, 78, 49], ⟨578, false, (492247/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 57, 3, 15, 78, 20, 22], ⟨578, true, (23381/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [30, 59, 77, 16, 76, 18], ⟨689, true, (28697/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [51, 19, 5, 11, 32, 68, 67], ⟨457, true, (134457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [51, 10, 36, 75, 39, 74], ⟨346, true, (109051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [52, 11, 37, 76, 50, 44], ⟨169, false, (492431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [43, 19, 17, 77, 79, 75, 31], ⟨368, true, (63841/500000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (63841/500000)⟩, ⟨169, false, (492431/1000000)⟩, ⟨346, true, (109051/1000000)⟩, ⟨457, true, (134457/1000000)⟩, ⟨689, true, (28697/200000)⟩, ⟨578, true, (23381/100000)⟩, ⟨578, false, (492247/1000000)⟩, ⟨378, false, (479079/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 20, 75, 2, 90, 37, 38], ⟨26, true, (67141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 21, 76, 3, 42, 80, 28], ⟨126, true, (201837/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [9, 66, 2, 77, 35, 27, 32], ⟨469, true, (86481/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 67, 3, 78, 52, 9], ⟨568, false, (395593/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [38, 71, 24, 74, 41, 93, 3], ⟨27, true, (67909/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 68, 15, 72, 36, 74, 35], ⟨478, true, (29499/200000)⟩⟩, ⟨.polynomial 38, [5, 93, 84], ⟨24, true, (160141/500000)⟩⟩, ⟨.polynomial 39, [24, 16, 80], ⟨39, true, (400297/1000000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (400297/1000000)⟩, ⟨24, true, (160141/500000)⟩, ⟨478, true, (29499/200000)⟩, ⟨27, true, (67909/500000)⟩, ⟨568, false, (395593/1000000)⟩, ⟨469, true, (86481/500000)⟩, ⟨126, true, (201837/1000000)⟩, ⟨26, true, (67141/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 40, [94, 93, 11], ⟨45, true, (320457/1000000)⟩⟩, ⟨.polynomial 0, [65, 94, 14], ⟨78, false, (109937/200000)⟩⟩, ⟨.polynomial 42, [64, 88, 8], ⟨146, false, (290829/500000)⟩⟩, ⟨.polynomial 68, [13, 86, 31], ⟨347, true, (151587/500000)⟩⟩, ⟨.polynomial 43, [14, 86, 9], ⟨349, true, (375013/1000000)⟩⟩, ⟨.polynomial 69, [35, 13, 79], ⟨138, true, (185451/500000)⟩⟩, ⟨.polynomial 44, [38, 87, 24], ⟨139, true, (11209/31250)⟩⟩, ⟨.polynomial 45, [90, 15, 79], ⟨378, true, (156841/500000)⟩⟩]
def state33 : List Endpoint := [⟨378, true, (156841/500000)⟩, ⟨139, true, (11209/31250)⟩, ⟨138, true, (185451/500000)⟩, ⟨349, true, (375013/1000000)⟩, ⟨347, true, (151587/500000)⟩, ⟨146, false, (290829/500000)⟩, ⟨78, false, (109937/200000)⟩, ⟨45, true, (320457/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [16, 90, 20], ⟨389, true, (364167/1000000)⟩⟩, ⟨.polynomial 47, [87, 11, 82], ⟨148, true, (66699/200000)⟩⟩, ⟨.polynomial 48, [37, 23, 83], ⟨158, true, (13457/31250)⟩⟩, ⟨.polynomial 49, [86, 29, 82], ⟨169, true, (62713/200000)⟩⟩, ⟨.polynomial 50, [85, 30, 43], ⟨189, true, (190407/500000)⟩⟩, ⟨.polynomial 51, [105, 104, 50, 37, 76], ⟨15, true, (124781/1000000)⟩⟩, ⟨.polynomial 52, [94, 33, 93, 4, 67], ⟨489, true, (71221/500000)⟩⟩, ⟨.polynomial 53, [14, 91, 1, 94, 68], ⟨59, true, (135317/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (135317/1000000)⟩, ⟨489, true, (71221/500000)⟩, ⟨15, true, (124781/1000000)⟩, ⟨189, true, (190407/500000)⟩, ⟨169, true, (62713/200000)⟩, ⟨158, true, (13457/31250)⟩, ⟨148, true, (66699/200000)⟩, ⟨389, true, (364167/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨59, true, (135317/1000000)⟩, ⟨489, true, (71221/500000)⟩, ⟨15, true, (124781/1000000)⟩, ⟨189, true, (190407/500000)⟩, ⟨169, true, (62713/200000)⟩, ⟨158, true, (13457/31250)⟩, ⟨148, true, (66699/200000)⟩, ⟨389, true, (364167/1000000)⟩, ⟨378, true, (156841/500000)⟩, ⟨139, true, (11209/31250)⟩, ⟨138, true, (185451/500000)⟩, ⟨349, true, (375013/1000000)⟩, ⟨347, true, (151587/500000)⟩, ⟨146, false, (290829/500000)⟩, ⟨78, false, (109937/200000)⟩, ⟨45, true, (320457/1000000)⟩, ⟨39, true, (400297/1000000)⟩, ⟨24, true, (160141/500000)⟩, ⟨27, true, (67909/500000)⟩, ⟨568, false, (395593/1000000)⟩, ⟨126, true, (201837/1000000)⟩, ⟨26, true, (67141/500000)⟩, ⟨368, true, (63841/500000)⟩, ⟨578, true, (23381/100000)⟩, ⟨357, true, (164419/1000000)⟩, ⟨146, true, (287123/1000000)⟩, ⟨78, true, (18203/62500)⟩, ⟨18, true, (10387/31250)⟩, ⟨789, true, (160249/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 29, 36, 37, 39, 40, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [60, 56, 59, 5, 33], ⟨589, true, (7957/50000)⟩⟩, ⟨.polynomial 55, [68, 56, 21, 59, 14], ⟨127, true, (143233/1000000)⟩⟩, ⟨.polynomial 57, [74, 54, 72, 25, 16], ⟨568, true, (78487/500000)⟩⟩, ⟨.polynomial 70, [73, 31, 72, 55, 17], ⟨689, true, (9033/62500)⟩⟩, ⟨.polynomial 58, [16, 4, 65, 19, 15, 77, 51], ⟨479, true, (120597/1000000)⟩⟩, ⟨.polynomial 71, [58, 81, 13, 7, 15, 78, 49], ⟨137, true, (69243/500000)⟩⟩, ⟨.polynomial 15, [14, 6, 13, 79, 67, 78, 53], ⟨789, true, (160703/1000000)⟩⟩, ⟨.polynomial 16, [11, 37, 69, 74, 16, 73, 48], ⟨136, true, (150371/1000000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (150371/1000000)⟩, ⟨789, true, (160703/1000000)⟩, ⟨137, true, (69243/500000)⟩, ⟨479, true, (120597/1000000)⟩, ⟨689, true, (9033/62500)⟩, ⟨568, true, (78487/500000)⟩, ⟨127, true, (143233/1000000)⟩, ⟨589, true, (7957/50000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 19, [62, 24, 78, 17, 35, 70, 43], ⟨16, true, (147097/1000000)⟩⟩, ⟨.polynomial 59, [61, 25, 35, 71, 79, 70, 44], ⟨67, true, (105743/1000000)⟩⟩, ⟨.polynomial 72, [35, 71, 65, 21, 68, 72, 46], ⟨467, true, (101779/1000000)⟩⟩, ⟨.polynomial 60, [38, 42, 14, 84, 82, 34, 54], ⟨157, true, (52283/500000)⟩⟩, ⟨.polynomial 22, [84, 63, 11, 2, 12, 64, 55], ⟨567, true, (107193/1000000)⟩⟩, ⟨.polynomial 23, [43, 68, 80, 76, 42, 2, 51], ⟨267, true, (97661/1000000)⟩⟩, ⟨.polynomial 62, [90, 66, 38, 84, 87, 36, 33], ⟨37, true, (189367/1000000)⟩⟩, ⟨.polynomial 27, [6, 85, 69], ⟨18, true, (333097/1000000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (333097/1000000)⟩, ⟨37, true, (189367/1000000)⟩, ⟨267, true, (97661/1000000)⟩, ⟨567, true, (107193/1000000)⟩, ⟨157, true, (52283/500000)⟩, ⟨467, true, (101779/1000000)⟩, ⟨67, true, (105743/1000000)⟩, ⟨16, true, (147097/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [6, 86, 68], ⟨78, true, (291743/1000000)⟩⟩, ⟨.polynomial 73, [87, 60, 13], ⟨69, false, (638967/1000000)⟩⟩, ⟨.polynomial 64, [76, 7, 73], ⟨146, true, (287779/1000000)⟩⟩, ⟨.polynomial 65, [27, 56], ⟨357, true, (164479/1000000)⟩⟩, ⟨.polynomial 66, [24, 33], ⟨149, true, (67639/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 87, 96, 42, 70, 66], ⟨56, false, (296553/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 9, 12, 95, 93, 78, 26], ⟨179, true, (3987/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 46, 6, 96, 23, 92], ⟨79, true, (118677/1000000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (118677/1000000)⟩, ⟨179, true, (3987/31250)⟩, ⟨56, false, (296553/500000)⟩, ⟨149, true, (67639/500000)⟩, ⟨357, true, (164479/1000000)⟩, ⟨146, true, (287779/1000000)⟩, ⟨69, false, (638967/1000000)⟩, ⟨78, true, (291743/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [68, 47, 7, 97, 72, 63, 88], ⟨347, false, (155487/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [69, 48, 8, 98, 71, 62], ⟨378, false, (239517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [70, 49, 9, 99, 70], ⟨578, false, (61469/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 78, 3, 17, 99, 24, 26], ⟨578, true, (47099/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [42, 80, 98, 18, 97, 21], ⟨689, true, (28921/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 22, 5, 12, 44, 89, 88], ⟨457, true, (134703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [72, 11, 50, 96, 60, 95], ⟨346, true, (27283/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 12, 51, 97, 71, 65], ⟨169, false, (492417/1000000)⟩⟩]
def state38 : List Endpoint := [⟨169, false, (492417/1000000)⟩, ⟨346, true, (27283/250000)⟩, ⟨457, true, (134703/1000000)⟩, ⟨689, true, (28921/200000)⟩, ⟨578, true, (47099/200000)⟩, ⟨578, false, (61469/125000)⟩, ⟨378, false, (239517/500000)⟩, ⟨347, false, (155487/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [64, 21, 18, 98, 100, 96, 40], ⟨368, true, (1277/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 22, 96, 2, 111, 50, 51], ⟨26, true, (67249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 23, 97, 3, 63, 101, 32], ⟨126, true, (201881/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [9, 87, 2, 98, 46, 30, 36], ⟨469, true, (17423/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 88, 3, 99, 73, 9], ⟨568, false, (395281/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [50, 92, 26, 95, 54, 114, 3], ⟨27, true, (67987/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 89, 15, 93, 44, 95, 39], ⟨478, true, (73879/500000)⟩⟩, ⟨.polynomial 38, [5, 114, 105], ⟨24, true, (160249/500000)⟩⟩]
def state39 : List Endpoint := [⟨24, true, (160249/500000)⟩, ⟨478, true, (73879/500000)⟩, ⟨27, true, (67987/500000)⟩, ⟨568, false, (395281/1000000)⟩, ⟨469, true, (17423/100000)⟩, ⟨126, true, (201881/1000000)⟩, ⟨26, true, (67249/500000)⟩, ⟨368, true, (1277/10000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨24, true, (160249/500000)⟩, ⟨478, true, (73879/500000)⟩, ⟨27, true, (67987/500000)⟩, ⟨568, false, (395281/1000000)⟩, ⟨469, true, (17423/100000)⟩, ⟨126, true, (201881/1000000)⟩, ⟨26, true, (67249/500000)⟩, ⟨368, true, (1277/10000)⟩, ⟨346, true, (27283/250000)⟩, ⟨457, true, (134703/1000000)⟩, ⟨689, true, (28921/200000)⟩, ⟨578, true, (47099/200000)⟩, ⟨79, true, (118677/1000000)⟩, ⟨179, true, (3987/31250)⟩, ⟨149, true, (67639/500000)⟩, ⟨357, true, (164479/1000000)⟩, ⟨146, true, (287779/1000000)⟩, ⟨78, true, (291743/1000000)⟩, ⟨18, true, (333097/1000000)⟩, ⟨37, true, (189367/1000000)⟩, ⟨157, true, (52283/500000)⟩, ⟨467, true, (101779/1000000)⟩, ⟨136, true, (150371/1000000)⟩, ⟨789, true, (160703/1000000)⟩, ⟨137, true, (69243/500000)⟩, ⟨59, true, (135317/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 16, 17, 19, 20, 21, 23, 24, 25, 28, 29, 32, 33, 34, 40, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 39, [19, 12, 58], ⟨39, true, (100261/250000)⟩⟩, ⟨.polynomial 40, [72, 71, 10], ⟨45, true, (320703/1000000)⟩⟩, ⟨.polynomial 0, [43, 72, 13], ⟨78, false, (137/250)⟩⟩, ⟨.polynomial 42, [42, 66, 8], ⟨146, false, (290807/500000)⟩⟩, ⟨.polynomial 68, [12, 64, 25], ⟨347, true, (303911/1000000)⟩⟩, ⟨.polynomial 43, [13, 64, 9], ⟨349, true, (188181/500000)⟩⟩, ⟨.polynomial 69, [28, 13, 57], ⟨138, true, (371071/1000000)⟩⟩, ⟨.polynomial 44, [31, 65, 20], ⟨139, true, (35907/100000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (35907/100000)⟩, ⟨138, true, (371071/1000000)⟩, ⟨349, true, (188181/500000)⟩, ⟨347, true, (303911/1000000)⟩, ⟨146, false, (290807/500000)⟩, ⟨78, false, (137/250)⟩, ⟨45, true, (320703/1000000)⟩, ⟨39, true, (100261/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 45, [68, 15, 57], ⟨378, true, (3137/10000)⟩⟩, ⟨.polynomial 46, [16, 68, 19], ⟨389, true, (73061/200000)⟩⟩, ⟨.polynomial 47, [65, 11, 60], ⟨148, true, (166879/500000)⟩⟩, ⟨.polynomial 48, [31, 22, 61], ⟨158, true, (433061/1000000)⟩⟩, ⟨.polynomial 49, [64, 25, 60], ⟨169, true, (19599/62500)⟩⟩, ⟨.polynomial 50, [63, 26, 36], ⟨189, true, (381287/1000000)⟩⟩, ⟨.polynomial 51, [83, 82, 39, 32, 54], ⟨15, true, (125061/1000000)⟩⟩, ⟨.polynomial 52, [72, 29, 71, 4, 45], ⟨489, true, (2851/20000)⟩⟩]
def state41 : List Endpoint := [⟨489, true, (2851/20000)⟩, ⟨15, true, (125061/1000000)⟩, ⟨189, true, (381287/1000000)⟩, ⟨169, true, (19599/62500)⟩, ⟨158, true, (433061/1000000)⟩, ⟨148, true, (166879/500000)⟩, ⟨389, true, (73061/200000)⟩, ⟨378, true, (3137/10000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [14, 69, 1, 72, 46], ⟨59, true, (135477/1000000)⟩⟩, ⟨.polynomial 54, [74, 70, 73, 5, 47], ⟨589, true, (159881/1000000)⟩⟩, ⟨.polynomial 55, [82, 70, 23, 73, 14], ⟨127, true, (143251/1000000)⟩⟩, ⟨.polynomial 57, [88, 68, 86, 30, 16], ⟨568, true, (78871/500000)⟩⟩, ⟨.polynomial 70, [87, 43, 86, 69, 17], ⟨689, true, (145049/1000000)⟩⟩, ⟨.polynomial 58, [16, 4, 79, 19, 15, 91, 65], ⟨479, true, (15117/125000)⟩⟩, ⟨.polynomial 71, [72, 95, 13, 7, 15, 92, 63], ⟨137, true, (138607/1000000)⟩⟩, ⟨.polynomial 15, [14, 6, 13, 93, 81, 92, 67], ⟨789, true, (40221/250000)⟩⟩]
def state42 : List Endpoint := [⟨789, true, (40221/250000)⟩, ⟨137, true, (138607/1000000)⟩, ⟨479, true, (15117/125000)⟩, ⟨689, true, (145049/1000000)⟩, ⟨568, true, (78871/500000)⟩, ⟨127, true, (143251/1000000)⟩, ⟨589, true, (159881/1000000)⟩, ⟨59, true, (135477/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 16, [11, 51, 83, 88, 16, 87, 62], ⟨136, true, (75207/500000)⟩⟩, ⟨.polynomial 19, [76, 24, 92, 17, 43, 84, 57], ⟨16, true, (29469/200000)⟩⟩, ⟨.polynomial 59, [75, 25, 43, 85, 93, 84, 58], ⟨67, true, (10591/100000)⟩⟩, ⟨.polynomial 72, [43, 85, 79, 21, 82, 86, 60], ⟨467, true, (102049/1000000)⟩⟩, ⟨.polynomial 60, [46, 56, 14, 98, 96, 39, 68], ⟨157, true, (1311/12500)⟩⟩, ⟨.polynomial 22, [98, 77, 11, 2, 12, 78, 69], ⟨567, true, (10733/100000)⟩⟩, ⟨.polynomial 23, [57, 82, 94, 90, 56, 2, 65], ⟨267, true, (48847/500000)⟩⟩, ⟨.polynomial 62, [104, 80, 46, 98, 101, 38, 34], ⟨37, true, (37907/200000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (37907/200000)⟩, ⟨267, true, (48847/500000)⟩, ⟨567, true, (10733/100000)⟩, ⟨157, true, (1311/12500)⟩, ⟨467, true, (102049/1000000)⟩, ⟨67, true, (10591/100000)⟩, ⟨16, true, (29469/200000)⟩, ⟨136, true, (75207/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [6, 99, 83], ⟨18, true, (66669/200000)⟩⟩, ⟨.polynomial 63, [6, 100, 82], ⟨78, true, (29191/100000)⟩⟩, ⟨.polynomial 73, [101, 74, 13], ⟨69, false, (319223/500000)⟩⟩, ⟨.polynomial 64, [90, 7, 87], ⟨146, true, (288049/1000000)⟩⟩, ⟨.polynomial 65, [27, 70], ⟨357, true, (20561/125000)⟩⟩, ⟨.polynomial 66, [24, 33], ⟨149, true, (135299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [85, 101, 110, 44, 84, 80], ⟨56, false, (593099/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 9, 12, 109, 107, 92, 26], ⟨179, true, (31897/250000)⟩⟩]
def state44 : List Endpoint := [⟨179, true, (31897/250000)⟩, ⟨56, false, (593099/1000000)⟩, ⟨149, true, (135299/1000000)⟩, ⟨357, true, (20561/125000)⟩, ⟨146, true, (288049/1000000)⟩, ⟨69, false, (319223/500000)⟩, ⟨78, true, (29191/100000)⟩, ⟨18, true, (66669/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨179, true, (31897/250000)⟩, ⟨149, true, (135299/1000000)⟩, ⟨357, true, (20561/125000)⟩, ⟨146, true, (288049/1000000)⟩, ⟨69, false, (319223/500000)⟩, ⟨78, true, (29191/100000)⟩, ⟨18, true, (66669/200000)⟩, ⟨37, true, (37907/200000)⟩, ⟨267, true, (48847/500000)⟩, ⟨157, true, (1311/12500)⟩, ⟨467, true, (102049/1000000)⟩, ⟨67, true, (10591/100000)⟩, ⟨136, true, (75207/500000)⟩, ⟨789, true, (40221/250000)⟩, ⟨137, true, (138607/1000000)⟩, ⟨479, true, (15117/125000)⟩, ⟨568, true, (78871/500000)⟩, ⟨127, true, (143251/1000000)⟩, ⟨589, true, (159881/1000000)⟩, ⟨59, true, (135477/1000000)⟩, ⟨489, true, (2851/20000)⟩, ⟨148, true, (166879/500000)⟩, ⟨378, true, (3137/10000)⟩, ⟨349, true, (188181/500000)⟩, ⟨78, false, (137/250)⟩, ⟨45, true, (320703/1000000)⟩, ⟨24, true, (160249/500000)⟩, ⟨27, true, (67987/500000)⟩, ⟨126, true, (201881/1000000)⟩, ⟨578, true, (47099/200000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨247, false, (118289/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 29, 31, 34, 37, 38, 40, 42, 45, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [44, 29, 5, 73, 19, 69], ⟨79, true, (29689/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [45, 30, 6, 74, 49, 40, 65], ⟨347, false, (15547/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [46, 31, 7, 75, 48, 40], ⟨378, false, (479019/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [47, 32, 8, 76, 47], ⟨578, false, (98317/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 55, 3, 15, 76, 20, 22], ⟨578, true, (236211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [29, 57, 75, 16, 74, 18], ⟨689, true, (3627/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [49, 19, 5, 11, 31, 66, 65], ⟨457, true, (26959/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [49, 10, 35, 73, 38, 72], ⟨346, true, (21833/200000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (21833/200000)⟩, ⟨457, true, (26959/200000)⟩, ⟨689, true, (3627/25000)⟩, ⟨578, true, (236211/1000000)⟩, ⟨578, false, (98317/200000)⟩, ⟨378, false, (479019/1000000)⟩, ⟨347, false, (15547/25000)⟩, ⟨79, true, (29689/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [50, 11, 36, 74, 48, 43], ⟨169, false, (123103/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [42, 19, 17, 75, 77, 73, 31], ⟨368, true, (127703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 20, 73, 2, 87, 36, 37], ⟨26, true, (26913/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 21, 74, 3, 41, 78, 28], ⟨126, true, (25237/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [9, 64, 2, 75, 35, 27, 32], ⟨469, true, (87361/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 65, 3, 76, 51, 9], ⟨568, false, (49397/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 65, 14, 69, 35, 71, 34], ⟨478, true, (147829/1000000)⟩⟩, ⟨.polynomial 39, [22, 14, 76], ⟨39, true, (401291/1000000)⟩⟩]
def state46 : List Endpoint := [⟨39, true, (401291/1000000)⟩, ⟨478, true, (147829/1000000)⟩, ⟨568, false, (49397/125000)⟩, ⟨469, true, (87361/500000)⟩, ⟨126, true, (25237/125000)⟩, ⟨26, true, (26913/200000)⟩, ⟨368, true, (127703/1000000)⟩, ⟨169, false, (123103/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [90, 89, 9], ⟨45, true, (64159/200000)⟩⟩, ⟨.polynomial 0, [61, 90, 12], ⟨78, false, (136821/250000)⟩⟩, ⟨.polynomial 42, [60, 84, 6], ⟨146, false, (581599/1000000)⟩⟩, ⟨.polynomial 68, [11, 82, 29], ⟨347, true, (152107/500000)⟩⟩, ⟨.polynomial 43, [12, 82, 7], ⟨349, true, (376887/1000000)⟩⟩, ⟨.polynomial 69, [33, 11, 75], ⟨138, true, (371117/1000000)⟩⟩, ⟨.polynomial 44, [36, 83, 22], ⟨139, true, (71839/200000)⟩⟩, ⟨.polynomial 45, [86, 13, 75], ⟨378, true, (313703/1000000)⟩⟩]
def state47 : List Endpoint := [⟨378, true, (313703/1000000)⟩, ⟨139, true, (71839/200000)⟩, ⟨138, true, (371117/1000000)⟩, ⟨349, true, (376887/1000000)⟩, ⟨347, true, (152107/500000)⟩, ⟨146, false, (581599/1000000)⟩, ⟨78, false, (136821/250000)⟩, ⟨45, true, (64159/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 46, [14, 86, 18], ⟨389, true, (365783/1000000)⟩⟩, ⟨.polynomial 47, [83, 10, 78], ⟨148, true, (333829/1000000)⟩⟩, ⟨.polynomial 48, [35, 21, 79], ⟨158, true, (434091/1000000)⟩⟩, ⟨.polynomial 49, [82, 27, 78], ⟨169, true, (78397/250000)⟩⟩, ⟨.polynomial 50, [81, 28, 41], ⟨189, true, (11921/31250)⟩⟩, ⟨.polynomial 51, [101, 100, 48, 35, 72], ⟨15, true, (3129/25000)⟩⟩, ⟨.polynomial 52, [90, 31, 89, 4, 64], ⟨489, true, (71289/500000)⟩⟩, ⟨.polynomial 53, [14, 87, 1, 90, 65], ⟨59, true, (27107/200000)⟩⟩]
def state48 : List Endpoint := [⟨59, true, (27107/200000)⟩, ⟨489, true, (71289/500000)⟩, ⟨15, true, (3129/25000)⟩, ⟨189, true, (11921/31250)⟩, ⟨169, true, (78397/250000)⟩, ⟨158, true, (434091/1000000)⟩, ⟨148, true, (333829/1000000)⟩, ⟨389, true, (365783/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨59, true, (27107/200000)⟩, ⟨489, true, (71289/500000)⟩, ⟨15, true, (3129/25000)⟩, ⟨189, true, (11921/31250)⟩, ⟨169, true, (78397/250000)⟩, ⟨158, true, (434091/1000000)⟩, ⟨148, true, (333829/1000000)⟩, ⟨389, true, (365783/1000000)⟩, ⟨378, true, (313703/1000000)⟩, ⟨139, true, (71839/200000)⟩, ⟨138, true, (371117/1000000)⟩, ⟨349, true, (376887/1000000)⟩, ⟨347, true, (152107/500000)⟩, ⟨146, false, (581599/1000000)⟩, ⟨78, false, (136821/250000)⟩, ⟨45, true, (64159/200000)⟩, ⟨39, true, (401291/1000000)⟩, ⟨568, false, (49397/125000)⟩, ⟨126, true, (25237/125000)⟩, ⟨26, true, (26913/200000)⟩, ⟨368, true, (127703/1000000)⟩, ⟨578, true, (236211/1000000)⟩, ⟨357, true, (20561/125000)⟩, ⟨146, true, (288049/1000000)⟩, ⟨78, true, (29191/100000)⟩, ⟨18, true, (66669/200000)⟩, ⟨789, true, (40221/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 27, 34, 35, 37, 38, 45, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [56, 52, 55, 5, 30], ⟨589, true, (80097/500000)⟩⟩, ⟨.polynomial 55, [64, 52, 19, 55, 14], ⟨127, true, (143257/1000000)⟩⟩, ⟨.polynomial 57, [70, 50, 68, 23, 16], ⟨568, true, (15807/100000)⟩⟩, ⟨.polynomial 70, [69, 29, 68, 51, 17], ⟨689, true, (14527/100000)⟩⟩, ⟨.polynomial 58, [16, 4, 61, 19, 15, 73, 47], ⟨479, true, (30267/250000)⟩⟩, ⟨.polynomial 71, [54, 77, 13, 7, 15, 74, 45], ⟨137, true, (17331/125000)⟩⟩, ⟨.polynomial 15, [14, 6, 13, 75, 63, 74, 49], ⟨789, true, (40239/250000)⟩⟩, ⟨.polynomial 16, [11, 35, 65, 70, 16, 69, 44], ⟨136, true, (150427/1000000)⟩⟩]
def state49 : List Endpoint := [⟨136, true, (150427/1000000)⟩, ⟨789, true, (40239/250000)⟩, ⟨137, true, (17331/125000)⟩, ⟨479, true, (30267/250000)⟩, ⟨689, true, (14527/100000)⟩, ⟨568, true, (15807/100000)⟩, ⟨127, true, (143257/1000000)⟩, ⟨589, true, (80097/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [58, 24, 74, 17, 33, 66, 40], ⟨16, true, (147429/1000000)⟩⟩, ⟨.polynomial 59, [57, 25, 33, 67, 75, 66, 41], ⟨67, true, (52983/500000)⟩⟩, ⟨.polynomial 72, [33, 67, 61, 21, 64, 68, 43], ⟨467, true, (25539/250000)⟩⟩, ⟨.polynomial 60, [36, 40, 14, 80, 78, 32, 50], ⟨157, true, (21001/200000)⟩⟩, ⟨.polynomial 22, [80, 59, 11, 2, 12, 60, 51], ⟨567, true, (13423/125000)⟩⟩, ⟨.polynomial 62, [85, 61, 35, 79, 82, 33, 30], ⟨37, true, (47397/250000)⟩⟩, ⟨.polynomial 27, [5, 80, 64], ⟨18, true, (333429/1000000)⟩⟩, ⟨.polynomial 63, [5, 81, 63], ⟨78, true, (145983/500000)⟩⟩]
def state50 : List Endpoint := [⟨78, true, (145983/500000)⟩, ⟨18, true, (333429/1000000)⟩, ⟨37, true, (47397/250000)⟩, ⟨567, true, (13423/125000)⟩, ⟨157, true, (21001/200000)⟩, ⟨467, true, (25539/250000)⟩, ⟨67, true, (52983/500000)⟩, ⟨16, true, (147429/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 73, [82, 55, 12], ⟨69, false, (25529/40000)⟩⟩, ⟨.polynomial 30, [9, 37, 67], ⟨138, true, (37113/100000)⟩⟩, ⟨.polynomial 64, [72, 7, 69], ⟨146, true, (72039/250000)⟩⟩, ⟨.polynomial 65, [27, 53], ⟨357, true, (16449/100000)⟩⟩, ⟨.polynomial 66, [24, 33], ⟨149, true, (67653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [67, 83, 92, 40, 66, 62], ⟨56, false, (296549/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 9, 12, 91, 89, 74, 26], ⟨179, true, (127589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [63, 44, 7, 92, 23, 88], ⟨79, true, (1856/15625)⟩⟩]
def state51 : List Endpoint := [⟨79, true, (1856/15625)⟩, ⟨179, true, (127589/1000000)⟩, ⟨56, false, (296549/500000)⟩, ⟨149, true, (67653/500000)⟩, ⟨357, true, (16449/100000)⟩, ⟨146, true, (72039/250000)⟩, ⟨138, true, (37113/100000)⟩, ⟨69, false, (25529/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [64, 45, 8, 93, 68, 59, 84], ⟨347, false, (621857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [65, 46, 9, 94, 67, 59], ⟨378, false, (239507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [66, 47, 10, 95, 66], ⟨578, false, (491529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 74, 3, 17, 95, 24, 26], ⟨578, true, (59129/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [42, 76, 94, 18, 93, 21], ⟨689, true, (72641/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 22, 5, 13, 44, 85, 84], ⟨457, true, (134831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [68, 11, 48, 92, 58, 91], ⟨346, true, (54589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [69, 12, 49, 93, 67, 62], ⟨169, false, (492411/1000000)⟩⟩]
def state52 : List Endpoint := [⟨169, false, (492411/1000000)⟩, ⟨346, true, (54589/500000)⟩, ⟨457, true, (134831/1000000)⟩, ⟨689, true, (72641/500000)⟩, ⟨578, true, (59129/250000)⟩, ⟨578, false, (491529/1000000)⟩, ⟨378, false, (239507/500000)⟩, ⟨347, false, (621857/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨169, false, (492411/1000000)⟩, ⟨346, true, (54589/500000)⟩, ⟨457, true, (134831/1000000)⟩, ⟨689, true, (72641/500000)⟩, ⟨578, true, (59129/250000)⟩, ⟨578, false, (491529/1000000)⟩, ⟨378, false, (239507/500000)⟩, ⟨347, false, (621857/1000000)⟩, ⟨79, true, (1856/15625)⟩, ⟨179, true, (127589/1000000)⟩, ⟨149, true, (67653/500000)⟩, ⟨357, true, (16449/100000)⟩, ⟨146, true, (72039/250000)⟩, ⟨138, true, (37113/100000)⟩, ⟨78, true, (145983/500000)⟩, ⟨18, true, (333429/1000000)⟩, ⟨37, true, (47397/250000)⟩, ⟨157, true, (21001/200000)⟩, ⟨467, true, (25539/250000)⟩, ⟨789, true, (40239/250000)⟩, ⟨137, true, (17331/125000)⟩, ⟨479, true, (30267/250000)⟩, ⟨127, true, (143257/1000000)⟩, ⟨59, true, (27107/200000)⟩, ⟨489, true, (71289/500000)⟩, ⟨148, true, (333829/1000000)⟩, ⟨378, true, (313703/1000000)⟩, ⟨349, true, (376887/1000000)⟩, ⟨368, true, (127703/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 25, 26, 27, 30, 32, 33, 38, 40, 43, 52, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [7, 18, 58, 1, 29, 62, 22], ⟨126, true, (201901/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [7, 48, 29, 59, 28, 22, 25], ⟨469, true, (174911/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [8, 49, 30, 60, 38, 7], ⟨568, false, (395141/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [3, 49, 12, 53, 28, 55, 27], ⟨478, true, (18481/125000)⟩⟩, ⟨.polynomial 39, [20, 12, 60], ⟨39, true, (100343/250000)⟩⟩, ⟨.polynomial 40, [74, 73, 7], ⟨45, true, (320831/1000000)⟩⟩, ⟨.polynomial 0, [48, 74, 10], ⟨78, false, (546979/1000000)⟩⟩, ⟨.polynomial 42, [47, 68, 6], ⟨146, false, (290797/500000)⟩⟩]
def state53 : List Endpoint := [⟨146, false, (290797/500000)⟩, ⟨78, false, (546979/1000000)⟩, ⟨45, true, (320831/1000000)⟩, ⟨39, true, (100343/250000)⟩, ⟨478, true, (18481/125000)⟩, ⟨568, false, (395141/1000000)⟩, ⟨469, true, (174911/1000000)⟩, ⟨126, true, (201901/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 68, [9, 66, 26], ⟨347, true, (152167/500000)⟩⟩, ⟨.polynomial 43, [10, 66, 7], ⟨349, true, (377089/1000000)⟩⟩, ⟨.polynomial 44, [30, 66, 19], ⟨139, true, (359237/1000000)⟩⟩, ⟨.polynomial 46, [39, 68, 14], ⟨389, true, (73197/200000)⟩⟩, ⟨.polynomial 47, [65, 8, 60], ⟨148, true, (41731/125000)⟩⟩, ⟨.polynomial 48, [30, 17, 61], ⟨158, true, (434521/1000000)⟩⟩, ⟨.polynomial 49, [64, 23, 60], ⟨169, true, (313589/1000000)⟩⟩, ⟨.polynomial 50, [63, 24, 34], ⟨189, true, (76309/200000)⟩⟩]
def state54 : List Endpoint := [⟨189, true, (76309/200000)⟩, ⟨169, true, (313589/1000000)⟩, ⟨158, true, (434521/1000000)⟩, ⟨148, true, (41731/125000)⟩, ⟨389, true, (73197/200000)⟩, ⟨139, true, (359237/1000000)⟩, ⟨349, true, (377089/1000000)⟩, ⟨347, true, (152167/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [83, 82, 39, 31, 57], ⟨15, true, (25039/200000)⟩⟩, ⟨.polynomial 52, [72, 27, 71, 4, 49], ⟨489, true, (71293/500000)⟩⟩, ⟨.polynomial 53, [12, 69, 1, 72, 50], ⟨59, true, (33889/250000)⟩⟩, ⟨.polynomial 54, [74, 70, 73, 5, 51], ⟨589, true, (6413/40000)⟩⟩, ⟨.polynomial 55, [82, 70, 19, 73, 12], ⟨127, true, (143259/1000000)⟩⟩, ⟨.polynomial 57, [88, 68, 86, 25, 14], ⟨568, true, (15821/100000)⟩⟩, ⟨.polynomial 70, [87, 41, 86, 69, 15], ⟨689, true, (145363/1000000)⟩⟩, ⟨.polynomial 58, [14, 4, 79, 17, 13, 91, 67], ⟨479, true, (121119/1000000)⟩⟩]
def state55 : List Endpoint := [⟨479, true, (121119/1000000)⟩, ⟨689, true, (145363/1000000)⟩, ⟨568, true, (15821/100000)⟩, ⟨127, true, (143259/1000000)⟩, ⟨589, true, (6413/40000)⟩, ⟨59, true, (33889/250000)⟩, ⟨489, true, (71293/500000)⟩, ⟨15, true, (25039/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 71, [72, 94, 50, 7, 37, 92, 66], ⟨137, true, (138661/1000000)⟩⟩, ⟨.polynomial 15, [51, 6, 13, 93, 81, 92, 69], ⟨789, true, (32197/200000)⟩⟩, ⟨.polynomial 16, [11, 56, 83, 88, 15, 87, 65], ⟨136, true, (4701/31250)⟩⟩, ⟨.polynomial 19, [76, 22, 92, 16, 42, 84, 61], ⟨16, true, (147457/1000000)⟩⟩, ⟨.polynomial 59, [75, 23, 42, 85, 93, 84, 62], ⟨67, true, (1656/15625)⟩⟩, ⟨.polynomial 72, [41, 85, 79, 19, 82, 86, 64], ⟨467, true, (51099/500000)⟩⟩, ⟨.polynomial 60, [45, 61, 14, 98, 96, 34, 71], ⟨157, true, (21011/200000)⟩⟩, ⟨.polynomial 62, [101, 78, 42, 96, 99, 59, 28], ⟨37, true, (94803/500000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (94803/500000)⟩, ⟨157, true, (21011/200000)⟩, ⟨467, true, (51099/500000)⟩, ⟨67, true, (1656/15625)⟩, ⟨16, true, (147457/1000000)⟩, ⟨136, true, (4701/31250)⟩, ⟨789, true, (32197/200000)⟩, ⟨137, true, (138661/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨37, true, (94803/500000)⟩, ⟨157, true, (21011/200000)⟩, ⟨467, true, (51099/500000)⟩, ⟨67, true, (1656/15625)⟩, ⟨16, true, (147457/1000000)⟩, ⟨136, true, (4701/31250)⟩, ⟨789, true, (32197/200000)⟩, ⟨137, true, (138661/1000000)⟩, ⟨479, true, (121119/1000000)⟩, ⟨689, true, (145363/1000000)⟩, ⟨568, true, (15821/100000)⟩, ⟨127, true, (143259/1000000)⟩, ⟨589, true, (6413/40000)⟩, ⟨59, true, (33889/250000)⟩, ⟨489, true, (71293/500000)⟩, ⟨169, true, (313589/1000000)⟩, ⟨148, true, (41731/125000)⟩, ⟨349, true, (377089/1000000)⟩, ⟨146, false, (290797/500000)⟩, ⟨78, false, (546979/1000000)⟩, ⟨45, true, (320831/1000000)⟩, ⟨126, true, (201901/1000000)⟩, ⟨578, true, (59129/250000)⟩, ⟨179, true, (127589/1000000)⟩, ⟨357, true, (16449/100000)⟩, ⟨378, true, (313703/1000000)⟩, ⟨368, true, (127703/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 22, 24, 25, 26, 31, 36, 41, 43, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 27, [4, 61, 45], ⟨18, true, (333457/1000000)⟩⟩, ⟨.polynomial 63, [4, 62, 44], ⟨78, true, (18249/62500)⟩⟩, ⟨.polynomial 73, [63, 39, 11], ⟨69, false, (159533/250000)⟩⟩, ⟨.polynomial 30, [8, 29, 48], ⟨138, true, (74227/200000)⟩⟩, ⟨.polynomial 74, [11, 56, 27], ⟨139, true, (1437/4000)⟩⟩, ⟨.polynomial 64, [54, 7, 51], ⟨146, true, (144099/500000)⟩⟩, ⟨.polynomial 66, [21, 24], ⟨149, true, (135307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [45, 29, 5, 71, 20, 67], ⟨79, true, (118793/1000000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (118793/1000000)⟩, ⟨149, true, (135307/1000000)⟩, ⟨146, true, (144099/500000)⟩, ⟨139, true, (1437/4000)⟩, ⟨138, true, (74227/200000)⟩, ⟨69, false, (159533/250000)⟩, ⟨78, true, (18249/62500)⟩, ⟨18, true, (333457/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [46, 30, 6, 72, 49, 42, 63], ⟨347, false, (12437/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [47, 31, 7, 73, 48, 42], ⟨378, false, (479013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [48, 32, 8, 74, 48], ⟨578, false, (491511/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 53, 3, 14, 74, 21, 23], ⟨578, true, (118323/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 55, 73, 15, 72, 18], ⟨689, true, (18171/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [50, 19, 5, 11, 33, 64, 63], ⟨457, true, (26969/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [50, 8, 35, 71, 42, 70], ⟨346, true, (109183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [51, 9, 36, 72, 50, 45], ⟨169, false, (49241/100000)⟩⟩]
def state58 : List Endpoint := [⟨169, false, (49241/100000)⟩, ⟨346, true, (109183/1000000)⟩, ⟨457, true, (26969/200000)⟩, ⟨689, true, (18171/125000)⟩, ⟨578, true, (118323/500000)⟩, ⟨578, false, (491511/1000000)⟩, ⟨378, false, (479013/1000000)⟩, ⟨347, false, (12437/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [7, 18, 70, 1, 43, 74, 27], ⟨126, true, (201903/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [7, 60, 43, 71, 34, 25, 31], ⟨469, true, (174983/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [8, 61, 44, 72, 51, 7], ⟨568, false, (395129/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [3, 61, 42, 65, 35, 67, 33], ⟨478, true, (147853/1000000)⟩⟩, ⟨.polynomial 39, [20, 12, 72], ⟨39, true, (401399/1000000)⟩⟩, ⟨.polynomial 40, [86, 85, 7], ⟨45, true, (64169/200000)⟩⟩, ⟨.polynomial 0, [60, 86, 10], ⟨78, false, (546849/1000000)⟩⟩, ⟨.polynomial 42, [59, 80, 6], ⟨146, false, (72699/125000)⟩⟩]
def state59 : List Endpoint := [⟨146, false, (72699/125000)⟩, ⟨78, false, (546849/1000000)⟩, ⟨45, true, (64169/200000)⟩, ⟨39, true, (401399/1000000)⟩, ⟨478, true, (147853/1000000)⟩, ⟨568, false, (395129/1000000)⟩, ⟨469, true, (174983/1000000)⟩, ⟨126, true, (201903/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 68, [9, 78, 26], ⟨347, true, (304381/1000000)⟩⟩, ⟨.polynomial 43, [10, 78, 7], ⟨349, true, (188583/500000)⟩⟩, ⟨.polynomial 46, [52, 79, 13], ⟨389, true, (366071/1000000)⟩⟩, ⟨.polynomial 47, [76, 7, 71], ⟨148, true, (333853/1000000)⟩⟩, ⟨.polynomial 48, [29, 16, 72], ⟨158, true, (434701/1000000)⟩⟩, ⟨.polynomial 51, [92, 91, 42, 28, 66], ⟨15, true, (15651/125000)⟩⟩, ⟨.polynomial 52, [81, 23, 80, 2, 59], ⟨489, true, (142587/1000000)⟩⟩, ⟨.polynomial 53, [9, 78, 1, 81, 60], ⟨59, true, (27113/200000)⟩⟩]
def state60 : List Endpoint := [⟨59, true, (27113/200000)⟩, ⟨489, true, (142587/1000000)⟩, ⟨15, true, (15651/125000)⟩, ⟨158, true, (434701/1000000)⟩, ⟨148, true, (333853/1000000)⟩, ⟨389, true, (366071/1000000)⟩, ⟨349, true, (188583/500000)⟩, ⟨347, true, (304381/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨59, true, (27113/200000)⟩, ⟨489, true, (142587/1000000)⟩, ⟨15, true, (15651/125000)⟩, ⟨158, true, (434701/1000000)⟩, ⟨389, true, (366071/1000000)⟩, ⟨349, true, (188583/500000)⟩, ⟨347, true, (304381/1000000)⟩, ⟨146, false, (72699/125000)⟩, ⟨78, false, (546849/1000000)⟩, ⟨45, true, (64169/200000)⟩, ⟨39, true, (401399/1000000)⟩, ⟨568, false, (395129/1000000)⟩, ⟨126, true, (201903/1000000)⟩, ⟨578, true, (118323/500000)⟩, ⟨146, true, (144099/500000)⟩, ⟨139, true, (1437/4000)⟩, ⟨138, true, (74227/200000)⟩, ⟨78, true, (18249/62500)⟩, ⟨18, true, (333457/1000000)⟩, ⟨789, true, (32197/200000)⟩, ⟨179, true, (127589/1000000)⟩, ⟨357, true, (16449/100000)⟩, ⟨378, true, (313703/1000000)⟩, ⟨368, true, (127703/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15, 20, 26, 27, 28, 30, 31, 38, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [45, 42, 44, 3, 26], ⟨589, true, (160379/1000000)⟩⟩, ⟨.polynomial 55, [53, 42, 13, 44, 8], ⟨127, true, (7163/50000)⟩⟩, ⟨.polynomial 57, [59, 40, 57, 15, 10], ⟨568, true, (15827/100000)⟩⟩, ⟨.polynomial 70, [58, 22, 57, 41, 11], ⟨689, true, (145403/1000000)⟩⟩, ⟨.polynomial 58, [10, 4, 50, 13, 9, 62, 39], ⟨479, true, (121139/1000000)⟩⟩, ⟨.polynomial 71, [44, 65, 27, 7, 21, 63, 38], ⟨137, true, (138667/1000000)⟩⟩, ⟨.polynomial 15, [28, 6, 10, 64, 52, 63, 41], ⟨789, true, (160997/1000000)⟩⟩, ⟨.polynomial 19, [47, 17, 62, 22, 25, 54, 34], ⟨16, true, (73733/500000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (73733/500000)⟩, ⟨789, true, (160997/1000000)⟩, ⟨137, true, (138667/1000000)⟩, ⟨479, true, (121139/1000000)⟩, ⟨689, true, (145403/1000000)⟩, ⟨568, true, (15827/100000)⟩, ⟨127, true, (7163/50000)⟩, ⟨589, true, (160379/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 59, [46, 18, 25, 55, 63, 54, 35], ⟨67, true, (10599/100000)⟩⟩, ⟨.polynomial 72, [23, 55, 50, 14, 52, 56, 37], ⟨467, true, (51107/500000)⟩⟩, ⟨.polynomial 62, [70, 48, 31, 65, 68, 33, 21], ⟨37, true, (189611/1000000)⟩⟩, ⟨.polynomial 27, [3, 66, 51], ⟨18, true, (166733/500000)⟩⟩, ⟨.polynomial 63, [3, 67, 50], ⟨78, true, (29199/100000)⟩⟩, ⟨.polynomial 73, [68, 45, 9], ⟨69, false, (159523/250000)⟩⟩, ⟨.polynomial 74, [8, 60, 34], ⟨139, true, (44907/125000)⟩⟩, ⟨.polynomial 64, [58, 5, 56], ⟨146, true, (144107/500000)⟩⟩]
def state62 : List Endpoint := [⟨146, true, (144107/500000)⟩, ⟨139, true, (44907/125000)⟩, ⟨69, false, (159523/250000)⟩, ⟨78, true, (29199/100000)⟩, ⟨18, true, (166733/500000)⟩, ⟨37, true, (189611/1000000)⟩, ⟨467, true, (51107/500000)⟩, ⟨67, true, (10599/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [49, 29, 3, 74, 16, 70], ⟨79, true, (118797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [50, 30, 4, 75, 53, 47, 66], ⟨347, false, (77731/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [51, 31, 5, 76, 52, 47], ⟨378, false, (119753/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 56, 2, 10, 76, 16, 18], ⟨578, true, (236701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [28, 58, 75, 11, 74, 13], ⟨689, true, (29081/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [53, 14, 4, 8, 30, 66, 65], ⟨457, true, (134851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 6, 34, 73, 47, 72], ⟨346, true, (21837/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [5, 13, 71, 0, 47, 75, 21], ⟨126, true, (12619/62500)⟩⟩]
def state63 : List Endpoint := [⟨126, true, (12619/62500)⟩, ⟨346, true, (21837/200000)⟩, ⟨457, true, (134851/1000000)⟩, ⟨689, true, (29081/200000)⟩, ⟨578, true, (236701/1000000)⟩, ⟨378, false, (119753/250000)⟩, ⟨347, false, (77731/125000)⟩, ⟨79, true, (118797/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨126, true, (12619/62500)⟩, ⟨346, true, (21837/200000)⟩, ⟨457, true, (134851/1000000)⟩, ⟨689, true, (29081/200000)⟩, ⟨578, true, (236701/1000000)⟩, ⟨378, false, (119753/250000)⟩, ⟨79, true, (118797/1000000)⟩, ⟨146, true, (144107/500000)⟩, ⟨139, true, (44907/125000)⟩, ⟨78, true, (29199/100000)⟩, ⟨18, true, (166733/500000)⟩, ⟨37, true, (189611/1000000)⟩, ⟨479, true, (121139/1000000)⟩, ⟨59, true, (27113/200000)⟩, ⟨489, true, (142587/1000000)⟩, ⟨349, true, (188583/500000)⟩, ⟨378, true, (313703/1000000)⟩, ⟨368, true, (127703/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 19, 24, 25, 29, 46, 47, 49, 50, 51, 52, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [5, 28, 17, 36, 15, 12, 14], ⟨469, true, (17501/100000)⟩⟩, ⟨.polynomial 39, [12, 7, 35], ⟨39, true, (6272/15625)⟩⟩, ⟨.polynomial 40, [47, 46, 4], ⟨45, true, (320851/1000000)⟩⟩, ⟨.polynomial 0, [27, 47, 7], ⟨78, false, (273397/500000)⟩⟩, ⟨.polynomial 43, [5, 39, 3], ⟨349, true, (75439/200000)⟩⟩, ⟨.polynomial 46, [22, 40, 8], ⟨389, true, (91527/250000)⟩⟩, ⟨.polynomial 51, [49, 48, 19, 16, 29], ⟨15, true, (31303/250000)⟩⟩, ⟨.polynomial 75, [53, 1, 5, 46, 32], ⟨239, true, (126301/1000000)⟩⟩]
def state64 : List Endpoint := [⟨239, true, (126301/1000000)⟩, ⟨15, true, (31303/250000)⟩, ⟨389, true, (91527/250000)⟩, ⟨349, true, (75439/200000)⟩, ⟨78, false, (273397/500000)⟩, ⟨45, true, (320851/1000000)⟩, ⟨39, true, (6272/15625)⟩, ⟨469, true, (17501/100000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [5, 39, 1, 41, 27], ⟨59, true, (8473/62500)⟩⟩, ⟨.polynomial 15, [25, 0, 3, 53, 43, 52, 35], ⟨789, true, (80501/500000)⟩⟩, ⟨.polynomial 19, [39, 8, 51, 18, 20, 45, 30], ⟨16, true, (147469/1000000)⟩⟩, ⟨.polynomial 59, [39, 9, 20, 46, 52, 45, 31], ⟨67, true, (13249/125000)⟩⟩, ⟨.polynomial 72, [19, 46, 42, 7, 44, 47, 33], ⟨467, true, (5111/50000)⟩⟩, ⟨.polynomial 27, [2, 54, 42], ⟨18, true, (333469/1000000)⟩⟩, ⟨.polynomial 63, [2, 55, 42], ⟨78, true, (36499/125000)⟩⟩, ⟨.polynomial 76, [3, 21, 42], ⟨69, true, (317789/1000000)⟩⟩]
def state65 : List Endpoint := [⟨69, true, (317789/1000000)⟩, ⟨78, true, (36499/125000)⟩, ⟨18, true, (333469/1000000)⟩, ⟨467, true, (5111/50000)⟩, ⟨67, true, (13249/125000)⟩, ⟨16, true, (147469/1000000)⟩, ⟨789, true, (80501/500000)⟩, ⟨59, true, (8473/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨69, true, (317789/1000000)⟩, ⟨78, true, (36499/125000)⟩, ⟨18, true, (333469/1000000)⟩, ⟨467, true, (5111/50000)⟩, ⟨67, true, (13249/125000)⟩, ⟨789, true, (80501/500000)⟩, ⟨239, true, (126301/1000000)⟩, ⟨78, false, (273397/500000)⟩, ⟨126, true, (12619/62500)⟩, ⟨346, true, (21837/200000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 34, 35, 38, 39, 44, 46, 48, 50, 52, 53, 54, 55, 56, 57, 59, 62] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 28, [9, 18, 3], ⟨347, true, (60881/200000)⟩⟩, ⟨.polynomial 64, [17, 4, 16], ⟨146, true, (14411/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 16, 25, 6, 24, 7], ⟨689, true, (7271/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [16, 0, 3, 26, 28, 24, 9], ⟨236, true, (96533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [16, 2, 12, 24, 14, 23], ⟨346, true, (54593/500000)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (54593/500000)⟩, ⟨236, true, (96533/1000000)⟩, ⟨689, true, (7271/50000)⟩, ⟨146, true, (14411/50000)⟩, ⟨347, true, (60881/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-333469/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-96533/1000000),[])]
def factor5 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-54593/500000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-60881/200000),[])]
def factor7 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-14411/50000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-36499/125000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation15
def factor15 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (333469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((333469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨236, true, (96533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((96533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (54593/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((54593/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (60881/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((60881/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (14411/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((14411/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (36499/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((36499/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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

def terminalBox : Box := [((31/251),(271513/500000)), ((31/251),(31657/55000)), ((105881/200000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((203229/500000),(845059/1000000)), ((212737/1000000),(23531/40000)), ((31/251),(295351/500000)), ((415497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(234111/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(271513/500000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((49259/125000),(220/251)), ((128199/1000000),(296653/500000)), ((31/251),(692847/1000000)), ((313149/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(237107/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(10962/15625)⟩, ⟨0,11,false,(237107/500000)⟩, ⟨1,0,false,(553493/1000000)⟩, ⟨1,10,true,(79179/100000)⟩, ⟨1,13,true,(163501/200000)⟩, ⟨2,0,false,(271513/500000)⟩, ⟨3,3,true,(262893/500000)⟩, ⟨4,7,true,(128199/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(271513/500000)), ((31/251),(31657/55000)), ((13009/25000),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((262893/500000),(220/251)), ((49259/125000),(17099/20000)), ((25937/125000),(23531/40000)), ((31/251),(329233/500000)), ((415497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(237107/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨5,6,false,(17099/20000)⟩, ⟨6,8,false,(26401/40000)⟩, ⟨7,7,false,(23531/40000)⟩, ⟨8,7,true,(25937/125000)⟩, ⟨9,9,true,(415497/1000000)⟩, ⟨10,8,false,(329233/500000)⟩, ⟨11,5,true,(262893/500000)⟩, ⟨12,2,true,(13009/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(271513/500000)), ((31/251),(31657/55000)), ((13009/25000),(220/251)), ((105881/200000),(220/251)), ((262893/500000),(220/251)), ((105881/200000),(220/251)), ((200973/500000),(423547/500000)), ((211659/1000000),(23531/40000)), ((31/251),(297607/500000)), ((415497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(94119/200000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨13,4,true,(262893/500000)⟩, ⟨14,6,true,(200973/500000)⟩, ⟨15,8,false,(297607/500000)⟩, ⟨0,11,false,(94119/200000)⟩, ⟨3,3,true,(105881/200000)⟩, ⟨5,6,false,(423547/500000)⟩, ⟨8,7,true,(211659/1000000)⟩, ⟨11,5,true,(105881/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(271513/500000)), ((31/251),(31657/55000)), ((262893/500000),(220/251)), ((265889/500000),(220/251)), ((105881/200000),(220/251)), ((105881/200000),(220/251)), ((404671/1000000),(845059/1000000)), ((212737/1000000),(23531/40000)), ((31/251),(592489/1000000)), ((415497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(234111/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup3 : List Cut := [⟨12,2,true,(262893/500000)⟩, ⟨13,4,true,(105881/200000)⟩, ⟨14,6,true,(404671/1000000)⟩, ⟨15,8,false,(592489/1000000)⟩, ⟨0,11,false,(234111/500000)⟩, ⟨3,3,true,(265889/500000)⟩, ⟨5,6,false,(845059/1000000)⟩, ⟨8,7,true,(212737/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨11,5,true,(265889/500000)⟩, ⟨12,2,true,(105881/200000)⟩, ⟨13,4,true,(265889/500000)⟩, ⟨14,6,true,(203229/500000)⟩, ⟨15,8,false,(295351/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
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
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((4315886815273/62750000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((5611287/125500000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4022460988269/276100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((28548201/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((356009782541/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7394278072143/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((60311025619/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1317362396143/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-58324420653/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb15 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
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
  have hf18 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,1,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb19 = some (Bracket.fact (6,2,9) false))
  let tb20 := (Bracket.fact (6,2,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (234111/500000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨128, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (234111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((234111/500000))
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
    cap_seed hs (4,5,1) true (234111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((234111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (16582210904541/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((16582210904541/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (16574854604541/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16574854604541/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (59022891/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((59022891/125500000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234666545403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234666545403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41376342459429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41376342459429/62750000000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (41376342459429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41376342459429/62750000000000))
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
    cap_seed hs (0,3,8) true (25171219419/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((25171219419/50000000000))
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
    cap_seed hs (0,3,4) true (26312642653/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26312642653/31500500000))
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
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265333454597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265333454597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (66477109/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-66477109/125500000))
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
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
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
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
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
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (3,7,9,5,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 73, 65], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [10, 52, 39], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [82, 67, 81, 75, 19], ⟨37, true, (178477/1000000)⟩⟩, ⟨.polynomial 3, [76, 67, 74, 68, 20], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [88, 64, 86, 67, 28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [0, 59, 66, 61, 11], ⟨234, true, (112677/1000000)⟩⟩, ⟨.polynomial 6, [0, 45, 65, 62, 19], ⟨346, true, (109503/1000000)⟩⟩, ⟨.polynomial 7, [79, 47, 78, 48, 25], ⟨589, true, (110999/1000000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (110999/1000000)⟩, ⟨346, true, (109503/1000000)⟩, ⟨234, true, (112677/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (178477/1000000)⟩, ⟨347, false, (138099/200000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 42, 60, 48, 11], ⟨359, true, (64967/500000)⟩⟩, ⟨.polynomial 9, [69, 38, 67, 47, 11], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [66, 44, 59, 52, 18], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [67, 40, 61, 49, 13], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [86, 4, 76, 53, 29], ⟨489, true, (108969/1000000)⟩⟩, ⟨.polynomial 13, [81, 5, 77, 47, 13], ⟨59, true, (108499/1000000)⟩⟩, ⟨.polynomial 14, [59, 0, 57, 87, 58, 86, 35], ⟨789, true, (8611/62500)⟩⟩, ⟨.polynomial 15, [45, 9, 61, 75, 64, 74, 27], ⟨136, true, (69553/500000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (69553/500000)⟩, ⟨789, true, (8611/62500)⟩, ⟨59, true, (108499/1000000)⟩, ⟨489, true, (108969/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨359, true, (64967/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 64, 55, 78, 75, 4, 14], ⟨126, true, (29447/200000)⟩⟩, ⟨.polynomial 17, [90, 60, 82, 8, 89, 61, 36], ⟨578, true, (75501/500000)⟩⟩, ⟨.polynomial 18, [49, 96, 84, 67, 87, 64, 22], ⟨16, true, (4713/40000)⟩⟩, ⟨.polynomial 19, [57, 62, 48, 72, 56, 63, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [13, 49, 68, 57, 75, 51, 26], ⟨467, true, (47003/500000)⟩⟩, ⟨.polynomial 21, [14, 48, 67, 58, 74, 52, 27], ⟨469, true, (2497/20000)⟩⟩, ⟨.polynomial 22, [94, 47, 14, 89, 8, 48, 37], ⟨567, true, (48463/500000)⟩⟩, ⟨.polynomial 23, [17, 55, 83, 71, 18, 2, 32], ⟨267, true, (12121/125000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (12121/125000)⟩, ⟨567, true, (48463/500000)⟩, ⟨469, true, (2497/20000)⟩, ⟨467, true, (47003/500000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨16, true, (4713/40000)⟩, ⟨578, true, (75501/500000)⟩, ⟨126, true, (29447/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 52, 66, 68, 80, 57, 32], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 25, [46, 22, 98], ⟨357, false, (302509/500000)⟩⟩, ⟨.polynomial 26, [99, 43, 8], ⟨78, false, (632493/1000000)⟩⟩, ⟨.polynomial 27, [8, 93, 58], ⟨18, true, (12153/40000)⟩⟩, ⟨.polynomial 28, [21, 76, 7], ⟨347, true, (296509/1000000)⟩⟩, ⟨.polynomial 29, [22, 75, 7], ⟨349, true, (327353/1000000)⟩⟩, ⟨.polynomial 30, [14, 77, 61], ⟨138, true, (162553/500000)⟩⟩, ⟨.polynomial 31, [69, 10, 63], ⟨146, true, (140003/500000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (140003/500000)⟩, ⟨138, true, (162553/500000)⟩, ⟨349, true, (327353/1000000)⟩, ⟨347, true, (296509/1000000)⟩, ⟨18, true, (12153/40000)⟩, ⟨78, false, (632493/1000000)⟩, ⟨357, false, (302509/500000)⟩, ⟨479, true, (19969/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 12, 61], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 33, [68, 15, 62], ⟨158, true, (168501/500000)⟩⟩, ⟨.polynomial 34, [6, 40], ⟨13, true, (13463/125000)⟩⟩, ⟨.polynomial 35, [80, 8], ⟨38, true, (106501/1000000)⟩⟩, ⟨.polynomial 36, [81, 10], ⟨358, true, (22799/200000)⟩⟩, ⟨.polynomial 37, [8, 47], ⟨357, true, (40119/250000)⟩⟩, ⟨.polynomial 38, [32], ⟨123, true, (112677/1000000)⟩⟩, ⟨.polynomial 39, [95], ⟨145, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (112677/1000000)⟩, ⟨357, true, (40119/250000)⟩, ⟨358, true, (22799/200000)⟩, ⟨38, true, (106501/1000000)⟩, ⟨13, true, (13463/125000)⟩, ⟨158, true, (168501/500000)⟩, ⟨148, true, (298813/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [64, 99, 116, 121, 63, 58], ⟨56, false, (296437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [60, 85, 37, 38, 118, 98, 81], ⟨457, true, (117361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [61, 86, 38, 39, 114, 5, 34], ⟨578, true, (35193/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [61, 1, 116, 118, 67, 57], ⟨247, false, (147091/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 21, 111, 117, 112, 78, 74], ⟨179, true, (1909/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [62, 2, 110, 118, 125, 9], ⟨37, true, (17991/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [63, 3, 111, 119, 63], ⟨78, false, (60753/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [64, 4, 112, 120, 33, 111], ⟨79, true, (108173/1000000)⟩⟩]
def state5 : List Endpoint := [⟨79, true, (108173/1000000)⟩, ⟨78, false, (60753/100000)⟩, ⟨37, true, (17991/100000)⟩, ⟨179, true, (1909/15625)⟩, ⟨247, false, (147091/250000)⟩, ⟨578, true, (35193/200000)⟩, ⟨457, true, (117361/1000000)⟩, ⟨56, false, (296437/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨79, true, (108173/1000000)⟩, ⟨78, false, (60753/100000)⟩, ⟨37, true, (17991/100000)⟩, ⟨179, true, (1909/15625)⟩, ⟨247, false, (147091/250000)⟩, ⟨578, true, (35193/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (112677/1000000)⟩, ⟨357, true, (40119/250000)⟩, ⟨358, true, (22799/200000)⟩, ⟨13, true, (13463/125000)⟩, ⟨158, true, (168501/500000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨146, true, (140003/500000)⟩, ⟨138, true, (162553/500000)⟩, ⟨349, true, (327353/1000000)⟩, ⟨347, true, (296509/1000000)⟩, ⟨18, true, (12153/40000)⟩, ⟨479, true, (19969/200000)⟩, ⟨267, true, (12121/125000)⟩, ⟨467, true, (47003/500000)⟩, ⟨16, true, (4713/40000)⟩, ⟨126, true, (29447/200000)⟩, ⟨136, true, (69553/500000)⟩, ⟨789, true, (8611/62500)⟩, ⟨59, true, (108499/1000000)⟩, ⟨489, true, (108969/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨359, true, (64967/500000)⟩, ⟨589, true, (110999/1000000)⟩, ⟨234, true, (112677/1000000)⟩, ⟨578, false, (100899/200000)⟩, ⟨149, false, (234111/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 79, 80, 82, 83, 84, 86, 88, 89, 90, 92, 93, 94, 96, 100, 102, 104, 105, 107, 108, 109, 112, 113, 114, 115, 116, 118, 120, 121, 123, 124, 125, 128, 130, 131, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [48, 5, 80, 86, 53, 42, 73], ⟨347, false, (155079/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [49, 6, 81, 87, 53, 10], ⟨357, false, (492399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 7, 82, 88, 53, 41], ⟨378, false, (219733/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [50, 62, 84, 24, 86, 49], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [51, 63, 85, 25, 93, 71, 70], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [52, 64, 86, 26, 90, 16], ⟨568, true, (15917/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 62, 6, 88, 95, 1, 71], ⟨457, true, (62067/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 63, 7, 89, 92, 1, 38], ⟨578, true, (197331/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (197331/1000000)⟩, ⟨457, true, (62067/500000)⟩, ⟨568, true, (15917/125000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (219733/500000)⟩, ⟨357, false, (492399/1000000)⟩, ⟨347, false, (155079/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 65, 89, 90, 87, 32], ⟨689, true, (127327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 22, 31, 85, 41, 83], ⟨346, true, (1713/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [55, 23, 32, 86, 53, 44], ⟨169, false, (124119/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [15, 31, 30, 87, 89, 84, 80], ⟨368, true, (153/1250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 76, 39, 28, 105, 104, 103], ⟨27, true, (118501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 77, 40, 29, 43, 78, 74], ⟨579, true, (48459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [13, 34, 85, 4, 107, 106, 1], ⟨26, true, (7837/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [14, 35, 86, 5, 22, 92, 44], ⟨126, true, (40231/200000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (40231/200000)⟩, ⟨26, true, (7837/62500)⟩, ⟨579, true, (48459/500000)⟩, ⟨27, true, (118501/1000000)⟩, ⟨368, true, (153/1250)⟩, ⟨169, false, (124119/250000)⟩, ⟨346, true, (1713/15625)⟩, ⟨689, true, (127327/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 78, 43, 24, 89, 82, 28], ⟨478, true, (130681/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [14, 74, 5, 88, 27, 101, 34], ⟨16, true, (70363/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [15, 75, 6, 89, 20, 98], ⟨67, true, (48557/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [16, 76, 7, 90, 34, 37, 45], ⟨469, true, (149921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [17, 77, 8, 91, 59, 53], ⟨568, false, (195249/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [56, 79, 4, 85, 95, 35], ⟨137, true, (125867/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [11, 78, 25, 82, 34, 85, 48], ⟨478, true, (8409/62500)⟩⟩, ⟨.polynomial 40, [8, 111, 99], ⟨24, true, (9731/31250)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (9731/31250)⟩, ⟨478, true, (8409/62500)⟩, ⟨137, true, (125867/1000000)⟩, ⟨568, false, (195249/500000)⟩, ⟨469, true, (149921/1000000)⟩, ⟨67, true, (48557/500000)⟩, ⟨16, true, (70363/500000)⟩, ⟨478, true, (130681/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨24, true, (9731/31250)⟩, ⟨478, true, (8409/62500)⟩, ⟨137, true, (125867/1000000)⟩, ⟨568, false, (195249/500000)⟩, ⟨469, true, (149921/1000000)⟩, ⟨67, true, (48557/500000)⟩, ⟨16, true, (70363/500000)⟩, ⟨126, true, (40231/200000)⟩, ⟨26, true, (7837/62500)⟩, ⟨579, true, (48459/500000)⟩, ⟨368, true, (153/1250)⟩, ⟨346, true, (1713/15625)⟩, ⟨689, true, (127327/1000000)⟩, ⟨578, true, (197331/1000000)⟩, ⟨457, true, (62067/500000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492399/1000000)⟩, ⟨79, true, (108173/1000000)⟩, ⟨37, true, (17991/100000)⟩, ⟨179, true, (1909/15625)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (112677/1000000)⟩, ⟨357, true, (40119/250000)⟩, ⟨146, true, (140003/500000)⟩, ⟨467, true, (47003/500000)⟩, ⟨136, true, (69553/500000)⟩, ⟨789, true, (8611/62500)⟩, ⟨59, true, (108499/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 22, 24, 26, 27, 28, 30, 31, 32, 37, 44, 47, 48, 49, 52, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 114, 115, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [18, 17, 60], ⟨39, true, (381083/1000000)⟩⟩, ⟨.polynomial 42, [77, 76, 15], ⟨45, true, (155067/500000)⟩⟩, ⟨.polynomial 0, [43, 77, 15], ⟨78, false, (146541/250000)⟩⟩, ⟨.polynomial 43, [9, 74, 55], ⟨18, true, (163363/500000)⟩⟩, ⟨.polynomial 44, [9, 75, 54], ⟨78, true, (141557/500000)⟩⟩, ⟨.polynomial 45, [44, 72, 12], ⟨146, false, (29117/50000)⟩⟩, ⟨.polynomial 46, [17, 68, 31], ⟨347, true, (148319/500000)⟩⟩, ⟨.polynomial 47, [18, 68, 11], ⟨349, true, (352553/1000000)⟩⟩]
def state9 : List Endpoint := [⟨349, true, (352553/1000000)⟩, ⟨347, true, (148319/500000)⟩, ⟨146, false, (29117/50000)⟩, ⟨78, true, (141557/500000)⟩, ⟨18, true, (163363/500000)⟩, ⟨78, false, (146541/250000)⟩, ⟨45, true, (155067/500000)⟩, ⟨39, true, (381083/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [34, 18, 60], ⟨138, true, (177253/500000)⟩⟩, ⟨.polynomial 49, [11, 69, 28], ⟨139, true, (341043/1000000)⟩⟩, ⟨.polynomial 50, [72, 20, 60], ⟨378, true, (771/2500)⟩⟩, ⟨.polynomial 51, [21, 72, 23], ⟨389, true, (342727/1000000)⟩⟩, ⟨.polynomial 52, [69, 13, 63], ⟨148, true, (10017/31250)⟩⟩, ⟨.polynomial 53, [68, 26, 64], ⟨158, true, (383331/1000000)⟩⟩, ⟨.polynomial 54, [67, 33, 63], ⟨169, true, (19261/62500)⟩⟩, ⟨.polynomial 55, [66, 34, 42], ⟨189, true, (44119/125000)⟩⟩]
def state10 : List Endpoint := [⟨189, true, (44119/125000)⟩, ⟨169, true, (19261/62500)⟩, ⟨158, true, (383331/1000000)⟩, ⟨148, true, (10017/31250)⟩, ⟨389, true, (342727/1000000)⟩, ⟨378, true, (771/2500)⟩, ⟨139, true, (341043/1000000)⟩, ⟨138, true, (177253/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [90, 88, 44, 12, 56], ⟨15, true, (114081/1000000)⟩⟩, ⟨.polynomial 3, [92, 87, 45, 12, 58], ⟨79, true, (54341/500000)⟩⟩, ⟨.polynomial 5, [40, 82, 87, 83, 51], ⟨234, true, (113607/1000000)⟩⟩, ⟨.polynomial 6, [0, 43, 86, 84, 58], ⟨346, true, (109929/1000000)⟩⟩, ⟨.polynomial 57, [79, 49, 78, 7, 41], ⟨489, true, (32937/250000)⟩⟩, ⟨.polynomial 58, [19, 75, 4, 79, 42], ⟨59, true, (4029/31250)⟩⟩, ⟨.polynomial 8, [88, 76, 85, 80, 43], ⟨359, true, (198817/1000000)⟩⟩, ⟨.polynomial 59, [82, 77, 81, 9, 44], ⟨589, true, (144767/1000000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (144767/1000000)⟩, ⟨359, true, (198817/1000000)⟩, ⟨59, true, (4029/31250)⟩, ⟨489, true, (32937/250000)⟩, ⟨346, true, (109929/1000000)⟩, ⟨234, true, (113607/1000000)⟩, ⟨79, true, (54341/500000)⟩, ⟨15, true, (114081/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [92, 77, 31, 81, 18], ⟨127, true, (35739/250000)⟩⟩, ⟨.polynomial 61, [99, 75, 96, 38, 22], ⟨568, true, (141417/1000000)⟩⟩, ⟨.polynomial 62, [77, 104, 15, 9, 17, 101, 67], ⟨137, true, (66979/500000)⟩⟩, ⟨.polynomial 14, [16, 5, 15, 102, 87, 101, 72], ⟨789, true, (31073/200000)⟩⟩, ⟨.polynomial 15, [13, 9, 89, 96, 18, 95, 66], ⟨136, true, (149767/1000000)⟩⟩, ⟨.polynomial 18, [81, 28, 100, 19, 25, 90, 60], ⟨16, true, (2307/15625)⟩⟩, ⟨.polynomial 63, [80, 29, 25, 91, 101, 90, 61], ⟨67, true, (106591/1000000)⟩⟩, ⟨.polynomial 19, [88, 19, 82, 23, 18, 91, 63], ⟨478, true, (27383/200000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (27383/200000)⟩, ⟨67, true, (106591/1000000)⟩, ⟨16, true, (2307/15625)⟩, ⟨136, true, (149767/1000000)⟩, ⟨789, true, (31073/200000)⟩, ⟨137, true, (66979/500000)⟩, ⟨568, true, (141417/1000000)⟩, ⟨127, true, (35739/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [28, 41, 16, 107, 104, 45, 72], ⟨157, true, (18903/200000)⟩⟩, ⟨.polynomial 20, [13, 84, 95, 20, 26, 85, 66], ⟨467, true, (102401/1000000)⟩⟩, ⟨.polynomial 22, [108, 83, 10, 3, 12, 84, 74], ⟨567, true, (104921/1000000)⟩⟩, ⟨.polynomial 23, [16, 88, 103, 97, 57, 1, 70], ⟨267, true, (49427/500000)⟩⟩, ⟨.polynomial 65, [114, 86, 59, 107, 111, 46, 39], ⟨37, true, (2419/12500)⟩⟩, ⟨.polynomial 27, [7, 108, 89], ⟨18, true, (20853/62500)⟩⟩, ⟨.polynomial 66, [7, 109, 88], ⟨78, true, (292591/1000000)⟩⟩, ⟨.polynomial 28, [19, 101, 5], ⟨347, true, (30533/100000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (30533/100000)⟩, ⟨78, true, (292591/1000000)⟩, ⟨18, true, (20853/62500)⟩, ⟨37, true, (2419/12500)⟩, ⟨267, true, (49427/500000)⟩, ⟨567, true, (104921/1000000)⟩, ⟨467, true, (102401/1000000)⟩, ⟨157, true, (18903/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (30533/100000)⟩, ⟨78, true, (292591/1000000)⟩, ⟨18, true, (20853/62500)⟩, ⟨37, true, (2419/12500)⟩, ⟨267, true, (49427/500000)⟩, ⟨567, true, (104921/1000000)⟩, ⟨467, true, (102401/1000000)⟩, ⟨157, true, (18903/200000)⟩, ⟨478, true, (27383/200000)⟩, ⟨67, true, (106591/1000000)⟩, ⟨136, true, (149767/1000000)⟩, ⟨789, true, (31073/200000)⟩, ⟨137, true, (66979/500000)⟩, ⟨568, true, (141417/1000000)⟩, ⟨127, true, (35739/250000)⟩, ⟨589, true, (144767/1000000)⟩, ⟨359, true, (198817/1000000)⟩, ⟨59, true, (4029/31250)⟩, ⟨489, true, (32937/250000)⟩, ⟨234, true, (113607/1000000)⟩, ⟨79, true, (54341/500000)⟩, ⟨169, true, (19261/62500)⟩, ⟨378, true, (771/2500)⟩, ⟨146, false, (29117/50000)⟩, ⟨45, true, (155067/500000)⟩, ⟨24, true, (9731/31250)⟩, ⟨126, true, (40231/200000)⟩, ⟨26, true, (7837/62500)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492399/1000000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 29, 34, 38, 40, 47, 48, 55, 56, 60, 61, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [57, 6, 54], ⟨146, true, (288401/1000000)⟩⟩, ⟨.polynomial 32, [58, 9, 53], ⟨148, true, (64583/200000)⟩⟩, ⟨.polynomial 34, [4, 36], ⟨13, true, (29569/250000)⟩⟩, ⟨.polynomial 36, [25, 32], ⟨358, true, (79979/500000)⟩⟩, ⟨.polynomial 67, [26, 39], ⟨357, true, (166619/1000000)⟩⟩, ⟨.polynomial 68, [26, 28], ⟨149, true, (132747/1000000)⟩⟩, ⟨.polynomial 38, [25], ⟨123, true, (113607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [56, 72, 82, 34, 55, 50], ⟨56, false, (591437/1000000)⟩⟩]
def state14 : List Endpoint := [⟨56, false, (591437/1000000)⟩, ⟨123, true, (113607/1000000)⟩, ⟨149, true, (132747/1000000)⟩, ⟨357, true, (166619/1000000)⟩, ⟨358, true, (79979/500000)⟩, ⟨13, true, (29569/250000)⟩, ⟨148, true, (64583/200000)⟩, ⟨146, true, (288401/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [52, 68, 28, 11, 80, 4, 23], ⟨578, true, (20759/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 14, 18, 82, 79, 64, 30], ⟨179, true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [52, 1, 11, 83, 52], ⟨78, false, (115181/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [53, 2, 12, 84, 28, 79], ⟨79, true, (4667/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [54, 3, 13, 85, 59, 49, 75], ⟨347, false, (307321/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [55, 4, 14, 86, 58, 48], ⟨378, false, (54869/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [56, 5, 15, 87, 56], ⟨578, false, (61363/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [43, 65, 3, 24, 87, 28, 30], ⟨578, true, (55303/250000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (55303/250000)⟩, ⟨578, false, (61363/125000)⟩, ⟨378, false, (54869/125000)⟩, ⟨347, false, (307321/500000)⟩, ⟨79, true, (4667/40000)⟩, ⟨78, false, (115181/200000)⟩, ⟨179, true, (25367/200000)⟩, ⟨578, true, (20759/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [5, 67, 85, 25, 84, 27], ⟨689, true, (137159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 28, 5, 18, 41, 76, 75], ⟨457, true, (4109/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 17, 44, 83, 37, 82], ⟨346, true, (111017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 18, 45, 84, 57, 51], ⟨169, false, (489871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 26, 24, 85, 87, 83, 42], ⟨368, true, (127047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [57, 78, 33, 21, 99, 46, 98], ⟨27, true, (126377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 79, 34, 22, 38, 80, 77], ⟨579, true, (104227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [10, 29, 85, 4, 101, 48, 1], ⟨26, true, (16509/125000)⟩⟩]
def state16 : List Endpoint := [⟨26, true, (16509/125000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨27, true, (126377/1000000)⟩, ⟨368, true, (127047/1000000)⟩, ⟨169, false, (489871/1000000)⟩, ⟨346, true, (111017/1000000)⟩, ⟨457, true, (4109/31250)⟩, ⟨689, true, (137159/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 30, 86, 5, 17, 90, 38], ⟨126, true, (8269/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [11, 76, 4, 87, 22, 96, 27], ⟨16, true, (7467/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 77, 5, 88, 61, 11], ⟨568, false, (382533/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [50, 81, 33, 84, 52, 104, 3], ⟨27, true, (134117/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [51, 82, 34, 85, 92, 38], ⟨137, true, (539/4000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [9, 79, 19, 83, 27, 85, 47], ⟨478, true, (36001/250000)⟩⟩, ⟨.polynomial 40, [6, 105, 95], ⟨24, true, (39759/125000)⟩⟩, ⟨.polynomial 41, [34, 19, 91], ⟨39, true, (80639/200000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (80639/200000)⟩, ⟨24, true, (39759/125000)⟩, ⟨478, true, (36001/250000)⟩, ⟨137, true, (539/4000)⟩, ⟨27, true, (134117/1000000)⟩, ⟨568, false, (382533/1000000)⟩, ⟨16, true, (7467/50000)⟩, ⟨126, true, (8269/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨39, true, (80639/200000)⟩, ⟨24, true, (39759/125000)⟩, ⟨478, true, (36001/250000)⟩, ⟨137, true, (539/4000)⟩, ⟨27, true, (134117/1000000)⟩, ⟨568, false, (382533/1000000)⟩, ⟨16, true, (7467/50000)⟩, ⟨126, true, (8269/40000)⟩, ⟨26, true, (16509/125000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨368, true, (127047/1000000)⟩, ⟨346, true, (111017/1000000)⟩, ⟨457, true, (4109/31250)⟩, ⟨689, true, (137159/1000000)⟩, ⟨578, true, (55303/250000)⟩, ⟨179, true, (25367/200000)⟩, ⟨123, true, (113607/1000000)⟩, ⟨149, true, (132747/1000000)⟩, ⟨357, true, (166619/1000000)⟩, ⟨146, true, (288401/1000000)⟩, ⟨78, true, (292591/1000000)⟩, ⟨467, true, (102401/1000000)⟩, ⟨157, true, (18903/200000)⟩, ⟨136, true, (149767/1000000)⟩, ⟨789, true, (31073/200000)⟩, ⟨59, true, (4029/31250)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 22, 25, 26, 27, 31, 33, 38, 39, 42, 43, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [68, 67, 12], ⟨45, true, (19843/62500)⟩⟩, ⟨.polynomial 0, [39, 68, 15], ⟨78, false, (562283/1000000)⟩⟩, ⟨.polynomial 43, [8, 66, 50], ⟨18, true, (16767/50000)⟩⟩, ⟨.polynomial 45, [39, 63, 10], ⟨146, false, (57677/100000)⟩⟩, ⟨.polynomial 46, [15, 61, 25], ⟨347, true, (153209/500000)⟩⟩, ⟨.polynomial 48, [28, 15, 53], ⟨138, true, (184907/500000)⟩⟩, ⟨.polynomial 49, [9, 61, 21], ⟨139, true, (70917/200000)⟩⟩, ⟨.polynomial 50, [64, 17, 53], ⟨378, true, (313047/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (313047/1000000)⟩, ⟨139, true, (70917/200000)⟩, ⟨138, true, (184907/500000)⟩, ⟨347, true, (153209/500000)⟩, ⟨146, false, (57677/100000)⟩, ⟨18, true, (16767/50000)⟩, ⟨78, false, (562283/1000000)⟩, ⟨45, true, (19843/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [18, 64, 21], ⟨389, true, (178603/500000)⟩⟩, ⟨.polynomial 52, [61, 11, 56], ⟨148, true, (82501/250000)⟩⟩, ⟨.polynomial 53, [32, 24, 57], ⟨158, true, (408727/1000000)⟩⟩, ⟨.polynomial 54, [60, 26, 56], ⟨169, true, (62567/200000)⟩⟩, ⟨.polynomial 55, [59, 27, 36], ⟨189, true, (469/1250)⟩⟩, ⟨.polynomial 56, [79, 78, 38, 10, 50], ⟨15, true, (122963/1000000)⟩⟩, ⟨.polynomial 5, [30, 72, 76, 73, 44], ⟨234, true, (56869/500000)⟩⟩, ⟨.polynomial 6, [0, 34, 75, 74, 51], ⟨346, true, (5553/50000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (5553/50000)⟩, ⟨234, true, (56869/500000)⟩, ⟨15, true, (122963/1000000)⟩, ⟨189, true, (469/1250)⟩, ⟨169, true, (62567/200000)⟩, ⟨158, true, (408727/1000000)⟩, ⟨148, true, (82501/250000)⟩, ⟨389, true, (178603/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [70, 33, 69, 6, 43], ⟨489, true, (879/6250)⟩⟩, ⟨.polynomial 58, [16, 67, 3, 70, 44], ⟨59, true, (66931/500000)⟩⟩, ⟨.polynomial 59, [72, 68, 71, 7, 45], ⟨589, true, (30497/200000)⟩⟩, ⟨.polynomial 60, [80, 68, 26, 71, 15], ⟨127, true, (29047/200000)⟩⟩, ⟨.polynomial 61, [86, 66, 84, 34, 18], ⟨568, true, (151373/1000000)⟩⟩, ⟨.polynomial 69, [85, 45, 84, 67, 19], ⟨689, true, (70241/500000)⟩⟩, ⟨.polynomial 62, [69, 92, 14, 8, 16, 89, 60], ⟨137, true, (139359/1000000)⟩⟩, ⟨.polynomial 14, [15, 5, 14, 90, 78, 89, 64], ⟨789, true, (159347/1000000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (159347/1000000)⟩, ⟨137, true, (139359/1000000)⟩, ⟨689, true, (70241/500000)⟩, ⟨568, true, (151373/1000000)⟩, ⟨127, true, (29047/200000)⟩, ⟨589, true, (30497/200000)⟩, ⟨59, true, (66931/500000)⟩, ⟨489, true, (879/6250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [12, 9, 80, 85, 17, 84, 59], ⟨136, true, (75927/500000)⟩⟩, ⟨.polynomial 18, [73, 25, 89, 18, 22, 81, 54], ⟨16, true, (153879/1000000)⟩⟩, ⟨.polynomial 63, [72, 26, 46, 82, 90, 81, 55], ⟨67, true, (55519/500000)⟩⟩, ⟨.polynomial 64, [24, 36, 14, 94, 92, 41, 64], ⟨157, true, (51579/500000)⟩⟩, ⟨.polynomial 20, [12, 75, 85, 18, 23, 76, 58], ⟨467, true, (10527/100000)⟩⟩, ⟨.polynomial 22, [95, 74, 10, 2, 11, 75, 66], ⟨567, true, (107157/1000000)⟩⟩, ⟨.polynomial 23, [15, 79, 91, 87, 46, 1, 62], ⟨267, true, (99349/1000000)⟩⟩, ⟨.polynomial 65, [101, 77, 49, 95, 98, 41, 36], ⟨37, true, (200173/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (200173/1000000)⟩, ⟨267, true, (99349/1000000)⟩, ⟨567, true, (107157/1000000)⟩, ⟨467, true, (10527/100000)⟩, ⟨157, true, (51579/500000)⟩, ⟨67, true, (55519/500000)⟩, ⟨16, true, (153879/1000000)⟩, ⟨136, true, (75927/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [6, 96, 80], ⟨18, true, (339879/1000000)⟩⟩, ⟨.polynomial 66, [6, 97, 79], ⟨78, true, (148519/500000)⟩⟩, ⟨.polynomial 70, [98, 71, 12], ⟨69, false, (643013/1000000)⟩⟩, ⟨.polynomial 31, [87, 6, 84], ⟨146, true, (29127/100000)⟩⟩, ⟨.polynomial 67, [28, 67], ⟨357, true, (16913/100000)⟩⟩, ⟨.polynomial 68, [25, 33], ⟨149, true, (136457/1000000)⟩⟩, ⟨.polynomial 38, [23], ⟨123, true, (56869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [83, 99, 108, 47, 82, 78], ⟨56, false, (29557/50000)⟩⟩]
def state22 : List Endpoint := [⟨56, false, (29557/50000)⟩, ⟨123, true, (56869/500000)⟩, ⟨149, true, (136457/1000000)⟩, ⟨357, true, (16913/100000)⟩, ⟨146, true, (29127/100000)⟩, ⟨69, false, (643013/1000000)⟩, ⟨78, true, (148519/500000)⟩, ⟨18, true, (339879/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨56, false, (29557/50000)⟩, ⟨123, true, (56869/500000)⟩, ⟨149, true, (136457/1000000)⟩, ⟨357, true, (16913/100000)⟩, ⟨146, true, (29127/100000)⟩, ⟨69, false, (643013/1000000)⟩, ⟨78, true, (148519/500000)⟩, ⟨18, true, (339879/1000000)⟩, ⟨37, true, (200173/1000000)⟩, ⟨267, true, (99349/1000000)⟩, ⟨567, true, (107157/1000000)⟩, ⟨467, true, (10527/100000)⟩, ⟨157, true, (51579/500000)⟩, ⟨67, true, (55519/500000)⟩, ⟨136, true, (75927/500000)⟩, ⟨789, true, (159347/1000000)⟩, ⟨137, true, (139359/1000000)⟩, ⟨568, true, (151373/1000000)⟩, ⟨127, true, (29047/200000)⟩, ⟨589, true, (30497/200000)⟩, ⟨59, true, (66931/500000)⟩, ⟨489, true, (879/6250)⟩, ⟨234, true, (56869/500000)⟩, ⟨169, true, (62567/200000)⟩, ⟨148, true, (82501/250000)⟩, ⟨378, true, (313047/1000000)⟩, ⟨146, false, (57677/100000)⟩, ⟨78, false, (562283/1000000)⟩, ⟨45, true, (19843/62500)⟩, ⟨24, true, (39759/125000)⟩, ⟨27, true, (134117/1000000)⟩, ⟨126, true, (8269/40000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨578, true, (55303/250000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 25, 28, 30, 32, 36, 38, 39, 41, 44, 47, 49, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 10, 13, 75, 73, 58, 23], ⟨179, true, (25517/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [47, 34, 7, 76, 21, 72], ⟨79, true, (119001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [48, 35, 8, 77, 52, 43, 68], ⟨347, false, (122557/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 36, 9, 78, 51, 42], ⟨378, false, (6856/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [50, 37, 10, 79, 50], ⟨578, false, (486457/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 58, 3, 18, 79, 22, 24], ⟨578, true, (115023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [33, 60, 78, 19, 77, 21], ⟨689, true, (141141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [52, 22, 5, 13, 35, 69, 68], ⟨457, true, (33453/250000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (33453/250000)⟩, ⟨689, true, (141141/1000000)⟩, ⟨578, true, (115023/500000)⟩, ⟨578, false, (486457/1000000)⟩, ⟨378, false, (6856/15625)⟩, ⟨347, false, (122557/200000)⟩, ⟨79, true, (119001/1000000)⟩, ⟨179, true, (25517/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [52, 12, 39, 76, 30, 75], ⟨346, true, (111433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [53, 13, 40, 77, 51, 45], ⟨169, false, (489189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 21, 19, 78, 80, 76, 35], ⟨368, true, (127781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 22, 76, 2, 91, 40, 41], ⟨26, true, (26927/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 23, 77, 3, 13, 81, 30], ⟨126, true, (207529/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 67, 2, 78, 52, 8], ⟨568, false, (379929/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [40, 71, 25, 74, 43, 93, 2], ⟨27, true, (34001/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 68, 14, 72, 39, 74, 36], ⟨478, true, (147113/1000000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (147113/1000000)⟩, ⟨27, true, (34001/250000)⟩, ⟨568, false, (379929/1000000)⟩, ⟨126, true, (207529/1000000)⟩, ⟨26, true, (26927/200000)⟩, ⟨368, true, (127781/1000000)⟩, ⟨169, false, (489189/1000000)⟩, ⟨346, true, (111433/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [4, 93, 84], ⟨24, true, (64127/200000)⟩⟩, ⟨.polynomial 41, [25, 15, 80], ⟨39, true, (206087/500000)⟩⟩, ⟨.polynomial 42, [94, 93, 10], ⟨45, true, (79953/250000)⟩⟩, ⟨.polynomial 0, [65, 94, 13], ⟨78, false, (553449/1000000)⟩⟩, ⟨.polynomial 45, [64, 88, 7], ⟨146, false, (287983/500000)⟩⟩, ⟨.polynomial 46, [12, 86, 32], ⟨347, true, (309703/1000000)⟩⟩, ⟨.polynomial 48, [36, 11, 78], ⟨138, true, (74527/200000)⟩⟩, ⟨.polynomial 49, [39, 86, 22], ⟨139, true, (44993/125000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (44993/125000)⟩, ⟨138, true, (74527/200000)⟩, ⟨347, true, (309703/1000000)⟩, ⟨146, false, (287983/500000)⟩, ⟨78, false, (553449/1000000)⟩, ⟨45, true, (79953/250000)⟩, ⟨39, true, (206087/500000)⟩, ⟨24, true, (64127/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 50, [89, 13, 78], ⟨378, true, (313781/1000000)⟩⟩, ⟨.polynomial 51, [14, 89, 18], ⟨389, true, (180961/500000)⟩⟩, ⟨.polynomial 52, [86, 10, 81], ⟨148, true, (333113/1000000)⟩⟩, ⟨.polynomial 53, [39, 21, 82], ⟨158, true, (106551/250000)⟩⟩, ⟨.polynomial 54, [85, 27, 81], ⟨169, true, (62717/200000)⟩⟩, ⟨.polynomial 55, [84, 28, 44], ⟨189, true, (94983/250000)⟩⟩, ⟨.polynomial 56, [104, 103, 50, 37, 75], ⟨15, true, (15693/125000)⟩⟩, ⟨.polynomial 5, [32, 97, 101, 98, 69], ⟨234, true, (28439/250000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (28439/250000)⟩, ⟨15, true, (15693/125000)⟩, ⟨189, true, (94983/250000)⟩, ⟨169, true, (62717/200000)⟩, ⟨158, true, (106551/250000)⟩, ⟨148, true, (333113/1000000)⟩, ⟨389, true, (180961/500000)⟩, ⟨378, true, (313781/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨234, true, (28439/250000)⟩, ⟨15, true, (15693/125000)⟩, ⟨189, true, (94983/250000)⟩, ⟨169, true, (62717/200000)⟩, ⟨158, true, (106551/250000)⟩, ⟨148, true, (333113/1000000)⟩, ⟨389, true, (180961/500000)⟩, ⟨378, true, (313781/1000000)⟩, ⟨139, true, (44993/125000)⟩, ⟨138, true, (74527/200000)⟩, ⟨347, true, (309703/1000000)⟩, ⟨146, false, (287983/500000)⟩, ⟨78, false, (553449/1000000)⟩, ⟨45, true, (79953/250000)⟩, ⟨39, true, (206087/500000)⟩, ⟨24, true, (64127/200000)⟩, ⟨27, true, (34001/250000)⟩, ⟨568, false, (379929/1000000)⟩, ⟨126, true, (207529/1000000)⟩, ⟨26, true, (26927/200000)⟩, ⟨368, true, (127781/1000000)⟩, ⟨578, true, (115023/500000)⟩, ⟨123, true, (56869/500000)⟩, ⟨149, true, (136457/1000000)⟩, ⟨357, true, (16913/100000)⟩, ⟨146, true, (29127/100000)⟩, ⟨78, true, (148519/500000)⟩, ⟨18, true, (339879/1000000)⟩, ⟨789, true, (159347/1000000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 26, 33, 34, 35, 36, 38, 39, 47, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [0, 25, 64, 63, 40], ⟨346, true, (111439/1000000)⟩⟩, ⟨.polynomial 57, [59, 24, 58, 6, 32], ⟨489, true, (17839/125000)⟩⟩, ⟨.polynomial 58, [15, 56, 3, 59, 33], ⟨59, true, (135353/1000000)⟩⟩, ⟨.polynomial 59, [61, 57, 60, 7, 34], ⟨589, true, (157797/1000000)⟩⟩, ⟨.polynomial 60, [69, 57, 22, 60, 15], ⟨127, true, (145567/1000000)⟩⟩, ⟨.polynomial 61, [75, 55, 73, 26, 17], ⟨568, true, (77637/500000)⟩⟩, ⟨.polynomial 69, [74, 34, 73, 56, 18], ⟨689, true, (71697/500000)⟩⟩, ⟨.polynomial 62, [58, 81, 14, 8, 16, 78, 49], ⟨137, true, (28137/200000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (28137/200000)⟩, ⟨689, true, (71697/500000)⟩, ⟨568, true, (77637/500000)⟩, ⟨127, true, (145567/1000000)⟩, ⟨589, true, (157797/1000000)⟩, ⟨59, true, (135353/1000000)⟩, ⟨489, true, (17839/125000)⟩, ⟨346, true, (111439/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [15, 5, 14, 79, 67, 78, 53], ⟨789, true, (160493/1000000)⟩⟩, ⟨.polynomial 15, [12, 9, 69, 74, 17, 73, 48], ⟨136, true, (76263/500000)⟩⟩, ⟨.polynomial 18, [62, 24, 78, 18, 37, 70, 43], ⟨16, true, (156537/1000000)⟩⟩, ⟨.polynomial 63, [61, 25, 37, 71, 79, 70, 44], ⟨67, true, (3529/31250)⟩⟩, ⟨.polynomial 64, [39, 41, 14, 83, 81, 33, 53], ⟨157, true, (105137/1000000)⟩⟩, ⟨.polynomial 20, [12, 64, 74, 18, 23, 65, 47], ⟨467, true, (6639/62500)⟩⟩, ⟨.polynomial 22, [84, 63, 10, 2, 11, 64, 55], ⟨567, true, (13541/125000)⟩⟩, ⟨.polynomial 23, [15, 68, 80, 76, 37, 1, 51], ⟨267, true, (9949/100000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (9949/100000)⟩, ⟨567, true, (13541/125000)⟩, ⟨467, true, (6639/62500)⟩, ⟨157, true, (105137/1000000)⟩, ⟨67, true, (3529/31250)⟩, ⟨16, true, (156537/1000000)⟩, ⟨136, true, (76263/500000)⟩, ⟨789, true, (160493/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [90, 66, 40, 84, 87, 36, 33], ⟨37, true, (202339/1000000)⟩⟩, ⟨.polynomial 27, [6, 85, 69], ⟨18, true, (342537/1000000)⟩⟩, ⟨.polynomial 66, [6, 86, 68], ⟨78, true, (18683/62500)⟩⟩, ⟨.polynomial 70, [87, 60, 12], ⟨69, false, (640101/1000000)⟩⟩, ⟨.polynomial 31, [76, 6, 73], ⟨146, true, (4566/15625)⟩⟩, ⟨.polynomial 67, [28, 56], ⟨357, true, (169527/1000000)⟩⟩, ⟨.polynomial 68, [25, 33], ⟨149, true, (137031/1000000)⟩⟩, ⟨.polynomial 38, [23], ⟨123, true, (28439/250000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (28439/250000)⟩, ⟨149, true, (137031/1000000)⟩, ⟨357, true, (169527/1000000)⟩, ⟨146, true, (4566/15625)⟩, ⟨69, false, (640101/1000000)⟩, ⟨78, true, (18683/62500)⟩, ⟨18, true, (342537/1000000)⟩, ⟨37, true, (202339/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [72, 88, 97, 43, 71, 67], ⟨56, false, (591027/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 10, 13, 96, 94, 79, 28], ⟨179, true, (127709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [68, 47, 7, 97, 23, 93], ⟨79, true, (59899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [69, 48, 8, 98, 73, 64, 89], ⟨347, false, (152999/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [70, 49, 9, 99, 72, 63], ⟨378, false, (438713/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [71, 50, 10, 100, 71], ⟨578, false, (484567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 79, 3, 18, 100, 24, 26], ⟨578, true, (23399/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [43, 81, 99, 19, 98, 22], ⟨689, true, (71793/500000)⟩⟩]
def state30 : List Endpoint := [⟨689, true, (71793/500000)⟩, ⟨578, true, (23399/100000)⟩, ⟨578, false, (484567/1000000)⟩, ⟨378, false, (438713/1000000)⟩, ⟨347, false, (152999/250000)⟩, ⟨79, true, (59899/500000)⟩, ⟨179, true, (127709/1000000)⟩, ⟨56, false, (591027/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [73, 23, 5, 13, 45, 90, 89], ⟨457, true, (134531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [73, 12, 51, 97, 33, 96], ⟨346, true, (55781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [74, 13, 52, 98, 72, 66], ⟨169, false, (489091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [65, 21, 19, 99, 101, 97, 42], ⟨368, true, (127897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 22, 97, 2, 112, 51, 52], ⟨26, true, (135431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 23, 98, 3, 13, 102, 32], ⟨126, true, (207729/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 88, 2, 99, 73, 8], ⟨568, false, (378823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [50, 92, 25, 95, 54, 114, 2], ⟨27, true, (68303/500000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (68303/500000)⟩, ⟨568, false, (378823/1000000)⟩, ⟨126, true, (207729/1000000)⟩, ⟨26, true, (135431/1000000)⟩, ⟨368, true, (127897/1000000)⟩, ⟨169, false, (489091/1000000)⟩, ⟨346, true, (55781/500000)⟩, ⟨457, true, (134531/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨27, true, (68303/500000)⟩, ⟨568, false, (378823/1000000)⟩, ⟨126, true, (207729/1000000)⟩, ⟨26, true, (135431/1000000)⟩, ⟨368, true, (127897/1000000)⟩, ⟨169, false, (489091/1000000)⟩, ⟨346, true, (55781/500000)⟩, ⟨457, true, (134531/1000000)⟩, ⟨689, true, (71793/500000)⟩, ⟨578, true, (23399/100000)⟩, ⟨79, true, (59899/500000)⟩, ⟨179, true, (127709/1000000)⟩, ⟨123, true, (28439/250000)⟩, ⟨149, true, (137031/1000000)⟩, ⟨357, true, (169527/1000000)⟩, ⟨146, true, (4566/15625)⟩, ⟨78, true, (18683/62500)⟩, ⟨18, true, (342537/1000000)⟩, ⟨37, true, (202339/1000000)⟩, ⟨467, true, (6639/62500)⟩, ⟨157, true, (105137/1000000)⟩, ⟨136, true, (76263/500000)⟩, ⟨789, true, (160493/1000000)⟩, ⟨137, true, (28137/200000)⟩, ⟨59, true, (135353/1000000)⟩, ⟨489, true, (17839/125000)⟩, ⟨148, true, (333113/1000000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 17, 18, 19, 21, 22, 23, 26, 27, 30, 31, 32, 37, 38, 45, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 47, 11, 51, 26, 53, 25], ⟨478, true, (148109/1000000)⟩⟩, ⟨.polynomial 40, [4, 72, 63], ⟨24, true, (321431/1000000)⟩⟩, ⟨.polynomial 41, [20, 12, 59], ⟨39, true, (415137/1000000)⟩⟩, ⟨.polynomial 42, [73, 72, 10], ⟨45, true, (320531/1000000)⟩⟩, ⟨.polynomial 0, [44, 73, 13], ⟨78, false, (109901/200000)⟩⟩, ⟨.polynomial 45, [43, 67, 7], ⟨146, false, (287883/500000)⟩⟩, ⟨.polynomial 46, [12, 65, 25], ⟨347, true, (155393/500000)⟩⟩, ⟨.polynomial 48, [28, 11, 57], ⟨138, true, (373423/1000000)⟩⟩]
def state32 : List Endpoint := [⟨138, true, (373423/1000000)⟩, ⟨347, true, (155393/500000)⟩, ⟨146, false, (287883/500000)⟩, ⟨78, false, (109901/200000)⟩, ⟨45, true, (320531/1000000)⟩, ⟨39, true, (415137/1000000)⟩, ⟨24, true, (321431/1000000)⟩, ⟨478, true, (148109/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [31, 65, 19], ⟨139, true, (180697/500000)⟩⟩, ⟨.polynomial 50, [68, 13, 57], ⟨378, true, (313897/1000000)⟩⟩, ⟨.polynomial 51, [14, 68, 18], ⟨389, true, (364483/1000000)⟩⟩, ⟨.polynomial 52, [65, 10, 60], ⟨148, true, (334109/1000000)⟩⟩, ⟨.polynomial 53, [32, 21, 61], ⟨158, true, (432127/1000000)⟩⟩, ⟨.polynomial 54, [64, 24, 60], ⟨169, true, (313709/1000000)⟩⟩, ⟨.polynomial 55, [63, 25, 36], ⟨189, true, (190601/500000)⟩⟩, ⟨.polynomial 56, [83, 82, 39, 32, 54], ⟨15, true, (31633/250000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (31633/250000)⟩, ⟨189, true, (190601/500000)⟩, ⟨169, true, (313709/1000000)⟩, ⟨158, true, (432127/1000000)⟩, ⟨148, true, (334109/1000000)⟩, ⟨389, true, (364483/1000000)⟩, ⟨378, true, (313897/1000000)⟩, ⟨139, true, (180697/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 5, [28, 76, 80, 77, 48], ⟨234, true, (113759/1000000)⟩⟩, ⟨.polynomial 6, [0, 32, 79, 78, 55], ⟨346, true, (111563/1000000)⟩⟩, ⟨.polynomial 57, [74, 31, 73, 6, 47], ⟨489, true, (143189/1000000)⟩⟩, ⟨.polynomial 58, [15, 71, 3, 74, 48], ⟨59, true, (2123/15625)⟩⟩, ⟨.polynomial 59, [76, 72, 75, 7, 49], ⟨589, true, (159597/1000000)⟩⟩, ⟨.polynomial 60, [84, 72, 23, 75, 15], ⟨127, true, (2913/20000)⟩⟩, ⟨.polynomial 61, [90, 70, 88, 31, 17], ⟨568, true, (2454/15625)⟩⟩, ⟨.polynomial 69, [89, 45, 88, 71, 18], ⟨689, true, (144617/1000000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (144617/1000000)⟩, ⟨568, true, (2454/15625)⟩, ⟨127, true, (2913/20000)⟩, ⟨589, true, (159597/1000000)⟩, ⟨59, true, (2123/15625)⟩, ⟨489, true, (143189/1000000)⟩, ⟨346, true, (111563/1000000)⟩, ⟨234, true, (113759/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 62, [73, 96, 14, 8, 16, 93, 64], ⟨137, true, (141139/1000000)⟩⟩, ⟨.polynomial 14, [15, 5, 14, 94, 82, 93, 68], ⟨789, true, (160969/1000000)⟩⟩, ⟨.polynomial 15, [12, 9, 84, 89, 17, 88, 63], ⟨136, true, (152697/1000000)⟩⟩, ⟨.polynomial 18, [77, 24, 93, 18, 44, 85, 58], ⟨16, true, (39383/250000)⟩⟩, ⟨.polynomial 63, [76, 25, 44, 86, 94, 85, 59], ⟨67, true, (113611/1000000)⟩⟩, ⟨.polynomial 64, [46, 56, 14, 98, 96, 38, 68], ⟨157, true, (53003/500000)⟩⟩, ⟨.polynomial 20, [12, 79, 89, 18, 23, 80, 62], ⟨467, true, (53267/500000)⟩⟩, ⟨.polynomial 22, [99, 78, 10, 2, 11, 79, 70], ⟨567, true, (5437/50000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (5437/50000)⟩, ⟨467, true, (53267/500000)⟩, ⟨157, true, (53003/500000)⟩, ⟨67, true, (113611/1000000)⟩, ⟨16, true, (39383/250000)⟩, ⟨136, true, (152697/1000000)⟩, ⟨789, true, (160969/1000000)⟩, ⟨137, true, (141139/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [15, 83, 95, 91, 44, 1, 66], ⟨267, true, (99533/1000000)⟩⟩, ⟨.polynomial 65, [105, 81, 47, 99, 102, 37, 34], ⟨37, true, (12691/62500)⟩⟩, ⟨.polynomial 27, [6, 100, 84], ⟨18, true, (85883/250000)⟩⟩, ⟨.polynomial 66, [6, 101, 83], ⟨78, true, (299611/1000000)⟩⟩, ⟨.polynomial 70, [102, 75, 12], ⟨69, false, (319439/500000)⟩⟩, ⟨.polynomial 31, [91, 6, 88], ⟨146, true, (146267/500000)⟩⟩, ⟨.polynomial 67, [28, 71], ⟨357, true, (169589/1000000)⟩⟩, ⟨.polynomial 68, [25, 33], ⟨149, true, (68573/500000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (68573/500000)⟩, ⟨357, true, (169589/1000000)⟩, ⟨146, true, (146267/500000)⟩, ⟨69, false, (319439/500000)⟩, ⟨78, true, (299611/1000000)⟩, ⟨18, true, (85883/250000)⟩, ⟨37, true, (12691/62500)⟩, ⟨267, true, (99533/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨149, true, (68573/500000)⟩, ⟨357, true, (169589/1000000)⟩, ⟨146, true, (146267/500000)⟩, ⟨69, false, (319439/500000)⟩, ⟨78, true, (299611/1000000)⟩, ⟨18, true, (85883/250000)⟩, ⟨37, true, (12691/62500)⟩, ⟨267, true, (99533/1000000)⟩, ⟨567, true, (5437/50000)⟩, ⟨467, true, (53267/500000)⟩, ⟨157, true, (53003/500000)⟩, ⟨67, true, (113611/1000000)⟩, ⟨136, true, (152697/1000000)⟩, ⟨789, true, (160969/1000000)⟩, ⟨137, true, (141139/1000000)⟩, ⟨568, true, (2454/15625)⟩, ⟨127, true, (2913/20000)⟩, ⟨589, true, (159597/1000000)⟩, ⟨59, true, (2123/15625)⟩, ⟨489, true, (143189/1000000)⟩, ⟨234, true, (113759/1000000)⟩, ⟨169, true, (313709/1000000)⟩, ⟨148, true, (334109/1000000)⟩, ⟨378, true, (313897/1000000)⟩, ⟨146, false, (287883/500000)⟩, ⟨78, false, (109901/200000)⟩, ⟨45, true, (320531/1000000)⟩, ⟨24, true, (321431/1000000)⟩, ⟨27, true, (68303/500000)⟩, ⟨126, true, (207729/1000000)⟩, ⟨26, true, (135431/1000000)⟩, ⟨578, true, (23399/100000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 26, 28, 30, 34, 35, 36, 38, 40, 42, 43, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 38, [20], ⟨123, true, (113759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [52, 68, 77, 31, 51, 47], ⟨56, false, (590991/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 10, 13, 76, 74, 59, 23], ⟨179, true, (127731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [48, 34, 7, 77, 21, 73], ⟨79, true, (120081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [49, 35, 8, 78, 53, 44, 69], ⟨347, false, (61171/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 36, 9, 79, 52, 43], ⟨378, false, (438687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [51, 37, 10, 80, 51], ⟨578, false, (120971/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 59, 3, 18, 80, 22, 24], ⟨578, true, (235669/1000000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (235669/1000000)⟩, ⟨578, false, (120971/250000)⟩, ⟨378, false, (438687/1000000)⟩, ⟨347, false, (61171/100000)⟩, ⟨79, true, (120081/1000000)⟩, ⟨179, true, (127731/1000000)⟩, ⟨56, false, (590991/1000000)⟩, ⟨123, true, (113759/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [33, 61, 79, 19, 78, 21], ⟨689, true, (144697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [53, 22, 5, 13, 35, 70, 69], ⟨457, true, (67393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 12, 39, 77, 30, 76], ⟨346, true, (27901/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 13, 40, 78, 52, 46], ⟨169, false, (244533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 21, 19, 79, 81, 77, 35], ⟨368, true, (31979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 22, 77, 2, 92, 40, 41], ⟨26, true, (33921/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 23, 78, 3, 13, 82, 30], ⟨126, true, (207793/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 68, 2, 79, 53, 8], ⟨568, false, (47303/125000)⟩⟩]
def state38 : List Endpoint := [⟨568, false, (47303/125000)⟩, ⟨126, true, (207793/1000000)⟩, ⟨26, true, (33921/250000)⟩, ⟨368, true, (31979/250000)⟩, ⟨169, false, (244533/500000)⟩, ⟨346, true, (27901/250000)⟩, ⟨457, true, (67393/500000)⟩, ⟨689, true, (144697/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [40, 72, 25, 75, 43, 94, 2], ⟨27, true, (136791/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 69, 14, 73, 39, 75, 36], ⟨478, true, (18549/125000)⟩⟩, ⟨.polynomial 40, [4, 94, 85], ⟨24, true, (80421/250000)⟩⟩, ⟨.polynomial 41, [25, 15, 81], ⟨39, true, (416137/1000000)⟩⟩, ⟨.polynomial 42, [95, 94, 10], ⟨45, true, (160393/500000)⟩⟩, ⟨.polynomial 0, [66, 95, 13], ⟨78, false, (273913/500000)⟩⟩, ⟨.polynomial 45, [65, 89, 7], ⟨146, false, (287851/500000)⟩⟩, ⟨.polynomial 46, [12, 87, 32], ⟨347, true, (155569/500000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (155569/500000)⟩, ⟨146, false, (287851/500000)⟩, ⟨78, false, (273913/500000)⟩, ⟨45, true, (160393/500000)⟩, ⟨39, true, (416137/1000000)⟩, ⟨24, true, (80421/250000)⟩, ⟨478, true, (18549/125000)⟩, ⟨27, true, (136791/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [36, 11, 79], ⟨138, true, (373613/1000000)⟩⟩, ⟨.polynomial 49, [39, 87, 22], ⟨139, true, (36187/100000)⟩⟩, ⟨.polynomial 50, [90, 13, 79], ⟨378, true, (78479/250000)⟩⟩, ⟨.polynomial 51, [14, 90, 18], ⟨389, true, (365613/1000000)⟩⟩, ⟨.polynomial 52, [87, 10, 82], ⟨148, true, (41799/125000)⟩⟩, ⟨.polynomial 53, [39, 21, 83], ⟨158, true, (17387/40000)⟩⟩, ⟨.polynomial 54, [86, 27, 82], ⟨169, true, (313731/1000000)⟩⟩, ⟨.polynomial 55, [85, 28, 44], ⟨189, true, (3817/10000)⟩⟩]
def state40 : List Endpoint := [⟨189, true, (3817/10000)⟩, ⟨169, true, (313731/1000000)⟩, ⟨158, true, (17387/40000)⟩, ⟨148, true, (41799/125000)⟩, ⟨389, true, (365613/1000000)⟩, ⟨378, true, (78479/250000)⟩, ⟨139, true, (36187/100000)⟩, ⟨138, true, (373613/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨189, true, (3817/10000)⟩, ⟨169, true, (313731/1000000)⟩, ⟨158, true, (17387/40000)⟩, ⟨148, true, (41799/125000)⟩, ⟨389, true, (365613/1000000)⟩, ⟨378, true, (78479/250000)⟩, ⟨139, true, (36187/100000)⟩, ⟨138, true, (373613/1000000)⟩, ⟨347, true, (155569/500000)⟩, ⟨146, false, (287851/500000)⟩, ⟨78, false, (273913/500000)⟩, ⟨45, true, (160393/500000)⟩, ⟨39, true, (416137/1000000)⟩, ⟨24, true, (80421/250000)⟩, ⟨27, true, (136791/1000000)⟩, ⟨568, false, (47303/125000)⟩, ⟨126, true, (207793/1000000)⟩, ⟨26, true, (33921/250000)⟩, ⟨368, true, (31979/250000)⟩, ⟨346, true, (27901/250000)⟩, ⟨578, true, (235669/1000000)⟩, ⟨123, true, (113759/1000000)⟩, ⟨149, true, (68573/500000)⟩, ⟨357, true, (169589/1000000)⟩, ⟨78, true, (299611/1000000)⟩, ⟨18, true, (85883/250000)⟩, ⟨789, true, (160969/1000000)⟩, ⟨59, true, (2123/15625)⟩, ⟨234, true, (113759/1000000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 31, 32, 33, 36, 37, 45, 50, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [70, 69, 27, 25, 41], ⟨15, true, (12689/100000)⟩⟩, ⟨.polynomial 57, [59, 23, 58, 4, 32], ⟨489, true, (14331/100000)⟩⟩, ⟨.polynomial 58, [13, 56, 1, 59, 33], ⟨59, true, (68029/500000)⟩⟩, ⟨.polynomial 59, [61, 57, 60, 5, 34], ⟨589, true, (160371/1000000)⟩⟩, ⟨.polynomial 60, [69, 57, 20, 60, 13], ⟨127, true, (145677/1000000)⟩⟩, ⟨.polynomial 61, [75, 55, 73, 25, 15], ⟨568, true, (78911/500000)⟩⟩, ⟨.polynomial 69, [74, 32, 73, 56, 16], ⟨689, true, (145141/1000000)⟩⟩, ⟨.polynomial 62, [58, 81, 12, 6, 14, 78, 49], ⟨137, true, (141291/1000000)⟩⟩]
def state41 : List Endpoint := [⟨137, true, (141291/1000000)⟩, ⟨689, true, (145141/1000000)⟩, ⟨568, true, (78911/500000)⟩, ⟨127, true, (145677/1000000)⟩, ⟨589, true, (160371/1000000)⟩, ⟨59, true, (68029/500000)⟩, ⟨489, true, (14331/100000)⟩, ⟨15, true, (12689/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 14, [13, 5, 12, 79, 67, 78, 53], ⟨789, true, (80579/500000)⟩⟩, ⟨.polynomial 15, [10, 37, 69, 74, 15, 73, 48], ⟨136, true, (152751/1000000)⟩⟩, ⟨.polynomial 18, [62, 22, 78, 16, 35, 70, 43], ⟨16, true, (3947/25000)⟩⟩, ⟨.polynomial 63, [61, 23, 35, 71, 79, 70, 44], ⟨67, true, (14231/125000)⟩⟩, ⟨.polynomial 64, [37, 41, 12, 83, 81, 32, 53], ⟨157, true, (26589/250000)⟩⟩, ⟨.polynomial 20, [32, 64, 74, 16, 21, 65, 47], ⟨467, true, (10663/100000)⟩⟩, ⟨.polynomial 22, [84, 63, 10, 2, 11, 64, 55], ⟨567, true, (108903/1000000)⟩⟩, ⟨.polynomial 23, [43, 68, 80, 76, 36, 1, 51], ⟨267, true, (49773/500000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (49773/500000)⟩, ⟨567, true, (108903/1000000)⟩, ⟨467, true, (10663/100000)⟩, ⟨157, true, (26589/250000)⟩, ⟨67, true, (14231/125000)⟩, ⟨16, true, (3947/25000)⟩, ⟨136, true, (152751/1000000)⟩, ⟨789, true, (80579/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [90, 66, 39, 84, 87, 34, 31], ⟨37, true, (20329/100000)⟩⟩, ⟨.polynomial 27, [6, 85, 69], ⟨18, true, (8597/25000)⟩⟩, ⟨.polynomial 66, [6, 86, 68], ⟨78, true, (37481/125000)⟩⟩, ⟨.polynomial 70, [87, 60, 12], ⟨69, false, (319177/500000)⟩⟩, ⟨.polynomial 31, [76, 6, 73], ⟨146, true, (29263/100000)⟩⟩, ⟨.polynomial 67, [26, 56], ⟨357, true, (169599/1000000)⟩⟩, ⟨.polynomial 68, [23, 31], ⟨149, true, (17147/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 87, 96, 40, 70, 66], ⟨56, false, (29549/50000)⟩⟩]
def state43 : List Endpoint := [⟨56, false, (29549/50000)⟩, ⟨149, true, (17147/125000)⟩, ⟨357, true, (169599/1000000)⟩, ⟨146, true, (29263/100000)⟩, ⟨69, false, (319177/500000)⟩, ⟨78, true, (37481/125000)⟩, ⟨18, true, (8597/25000)⟩, ⟨37, true, (20329/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 9, 12, 95, 93, 78, 25], ⟨179, true, (25547/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 45, 6, 96, 22, 92], ⟨79, true, (120181/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [68, 46, 7, 97, 72, 63, 88], ⟨347, false, (611611/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [69, 47, 8, 98, 71, 62], ⟨378, false, (219339/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [70, 48, 9, 99, 70], ⟨578, false, (483647/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 78, 3, 17, 99, 23, 25], ⟨578, true, (23639/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [40, 80, 98, 18, 97, 21], ⟨689, true, (145173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 22, 5, 12, 42, 89, 88], ⟨457, true, (67441/500000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (67441/500000)⟩, ⟨689, true, (145173/1000000)⟩, ⟨578, true, (23639/100000)⟩, ⟨578, false, (483647/1000000)⟩, ⟨378, false, (219339/500000)⟩, ⟨347, false, (611611/1000000)⟩, ⟨79, true, (120181/1000000)⟩, ⟨179, true, (25547/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨457, true, (67441/500000)⟩, ⟨689, true, (145173/1000000)⟩, ⟨578, true, (23639/100000)⟩, ⟨578, false, (483647/1000000)⟩, ⟨378, false, (219339/500000)⟩, ⟨347, false, (611611/1000000)⟩, ⟨79, true, (120181/1000000)⟩, ⟨179, true, (25547/200000)⟩, ⟨149, true, (17147/125000)⟩, ⟨357, true, (169599/1000000)⟩, ⟨146, true, (29263/100000)⟩, ⟨78, true, (37481/125000)⟩, ⟨18, true, (8597/25000)⟩, ⟨37, true, (20329/100000)⟩, ⟨267, true, (49773/500000)⟩, ⟨467, true, (10663/100000)⟩, ⟨157, true, (26589/250000)⟩, ⟨136, true, (152751/1000000)⟩, ⟨789, true, (80579/500000)⟩, ⟨137, true, (141291/1000000)⟩, ⟨127, true, (145677/1000000)⟩, ⟨59, true, (68029/500000)⟩, ⟨489, true, (14331/100000)⟩, ⟨148, true, (41799/125000)⟩, ⟨378, true, (78479/250000)⟩, ⟨24, true, (80421/250000)⟩, ⟨27, true, (136791/1000000)⟩, ⟨126, true, (207793/1000000)⟩, ⟨123, true, (113759/1000000)⟩, ⟨234, true, (113759/1000000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨247, false, (147091/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 24, 27, 29, 30, 35, 37, 45, 46, 48, 53, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [40, 10, 27, 64, 29, 63], ⟨346, true, (1744/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [41, 11, 28, 65, 39, 34], ⟨169, false, (244529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [33, 17, 16, 66, 68, 64, 26], ⟨368, true, (127919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 18, 64, 2, 78, 28, 29], ⟨26, true, (33941/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 19, 65, 3, 32, 69, 24], ⟨126, true, (207813/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 55, 2, 66, 41, 8], ⟨568, false, (75657/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [4, 55, 13, 59, 29, 61, 28], ⟨478, true, (14847/100000)⟩⟩, ⟨.polynomial 41, [20, 13, 66], ⟨39, true, (416471/1000000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (416471/1000000)⟩, ⟨478, true, (14847/100000)⟩, ⟨568, false, (75657/200000)⟩, ⟨126, true, (207813/1000000)⟩, ⟨26, true, (33941/250000)⟩, ⟨368, true, (127919/1000000)⟩, ⟨169, false, (244529/500000)⟩, ⟨346, true, (1744/15625)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 42, [80, 79, 8], ⟨45, true, (160441/500000)⟩⟩, ⟨.polynomial 0, [51, 80, 11], ⟨78, false, (109421/200000)⟩⟩, ⟨.polynomial 45, [50, 74, 5], ⟨146, false, (287841/500000)⟩⟩, ⟨.polynomial 46, [10, 72, 26], ⟨347, true, (155623/500000)⟩⟩, ⟨.polynomial 48, [29, 9, 64], ⟨138, true, (37367/100000)⟩⟩, ⟨.polynomial 49, [32, 72, 20], ⟨139, true, (181013/500000)⟩⟩, ⟨.polynomial 50, [75, 11, 64], ⟨378, true, (313919/1000000)⟩⟩, ⟨.polynomial 51, [12, 75, 16], ⟨389, true, (91523/250000)⟩⟩]
def state46 : List Endpoint := [⟨389, true, (91523/250000)⟩, ⟨378, true, (313919/1000000)⟩, ⟨139, true, (181013/500000)⟩, ⟨138, true, (37367/100000)⟩, ⟨347, true, (155623/500000)⟩, ⟨146, false, (287841/500000)⟩, ⟨78, false, (109421/200000)⟩, ⟨45, true, (160441/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [72, 9, 67], ⟨148, true, (33447/100000)⟩⟩, ⟨.polynomial 53, [33, 19, 68], ⟨158, true, (217873/500000)⟩⟩, ⟨.polynomial 54, [71, 25, 67], ⟨169, true, (62747/200000)⟩⟩, ⟨.polynomial 55, [70, 26, 37], ⟨189, true, (381893/1000000)⟩⟩, ⟨.polynomial 56, [90, 89, 41, 32, 61], ⟨15, true, (15877/125000)⟩⟩, ⟨.polynomial 57, [79, 29, 78, 4, 53], ⟨489, true, (143343/1000000)⟩⟩, ⟨.polynomial 58, [13, 76, 1, 79, 54], ⟨59, true, (1089/8000)⟩⟩, ⟨.polynomial 59, [81, 77, 80, 5, 55], ⟨589, true, (160697/1000000)⟩⟩]
def state47 : List Endpoint := [⟨589, true, (160697/1000000)⟩, ⟨59, true, (1089/8000)⟩, ⟨489, true, (143343/1000000)⟩, ⟨15, true, (15877/125000)⟩, ⟨189, true, (381893/1000000)⟩, ⟨169, true, (62747/200000)⟩, ⟨158, true, (217873/500000)⟩, ⟨148, true, (33447/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [89, 77, 19, 80, 13], ⟨127, true, (29137/200000)⟩⟩, ⟨.polynomial 61, [95, 75, 93, 27, 15], ⟨568, true, (19769/125000)⟩⟩, ⟨.polynomial 69, [94, 44, 93, 76, 16], ⟨689, true, (36341/250000)⟩⟩, ⟨.polynomial 62, [78, 101, 12, 6, 14, 98, 69], ⟨137, true, (70671/500000)⟩⟩, ⟨.polynomial 14, [13, 5, 12, 99, 87, 98, 73], ⟨789, true, (80617/500000)⟩⟩, ⟨.polynomial 15, [10, 58, 89, 94, 15, 93, 68], ⟨136, true, (2387/15625)⟩⟩, ⟨.polynomial 18, [82, 22, 98, 16, 42, 90, 64], ⟨16, true, (78999/500000)⟩⟩, ⟨.polynomial 63, [81, 23, 42, 91, 99, 90, 65], ⟨67, true, (14241/125000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (14241/125000)⟩, ⟨16, true, (78999/500000)⟩, ⟨136, true, (2387/15625)⟩, ⟨789, true, (80617/500000)⟩, ⟨137, true, (70671/500000)⟩, ⟨689, true, (36341/250000)⟩, ⟨568, true, (19769/125000)⟩, ⟨127, true, (29137/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨67, true, (14241/125000)⟩, ⟨16, true, (78999/500000)⟩, ⟨136, true, (2387/15625)⟩, ⟨789, true, (80617/500000)⟩, ⟨137, true, (70671/500000)⟩, ⟨689, true, (36341/250000)⟩, ⟨568, true, (19769/125000)⟩, ⟨127, true, (29137/200000)⟩, ⟨589, true, (160697/1000000)⟩, ⟨59, true, (1089/8000)⟩, ⟨489, true, (143343/1000000)⟩, ⟨189, true, (381893/1000000)⟩, ⟨169, true, (62747/200000)⟩, ⟨148, true, (33447/100000)⟩, ⟨378, true, (313919/1000000)⟩, ⟨347, true, (155623/500000)⟩, ⟨146, false, (287841/500000)⟩, ⟨78, false, (109421/200000)⟩, ⟨45, true, (160441/500000)⟩, ⟨568, false, (75657/200000)⟩, ⟨126, true, (207813/1000000)⟩, ⟨26, true, (33941/250000)⟩, ⟨368, true, (127919/1000000)⟩, ⟨346, true, (1744/15625)⟩, ⟨578, true, (23639/100000)⟩, ⟨357, true, (169599/1000000)⟩, ⟨18, true, (8597/25000)⟩, ⟨123, true, (113759/1000000)⟩, ⟨234, true, (113759/1000000)⟩, ⟨579, true, (104227/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26312642653/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 20, 21, 22, 23, 26, 27, 28, 29, 31, 34, 41, 44, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [26, 29, 11, 68, 66, 24, 39], ⟨157, true, (53247/500000)⟩⟩, ⟨.polynomial 20, [24, 50, 60, 14, 16, 51, 34], ⟨467, true, (106657/1000000)⟩⟩, ⟨.polynomial 22, [69, 49, 10, 2, 11, 50, 41], ⟨567, true, (108967/1000000)⟩⟩, ⟨.polynomial 65, [74, 51, 28, 68, 71, 25, 22], ⟨37, true, (25421/125000)⟩⟩, ⟨.polynomial 27, [5, 69, 54], ⟨18, true, (171999/500000)⟩⟩, ⟨.polynomial 66, [5, 70, 53], ⟨78, true, (37491/125000)⟩⟩, ⟨.polynomial 70, [71, 45, 11], ⟨69, false, (638131/1000000)⟩⟩, ⟨.polynomial 30, [9, 29, 57], ⟨138, true, (373687/1000000)⟩⟩]
def state49 : List Endpoint := [⟨138, true, (373687/1000000)⟩, ⟨69, false, (638131/1000000)⟩, ⟨78, true, (37491/125000)⟩, ⟨18, true, (171999/500000)⟩, ⟨37, true, (25421/125000)⟩, ⟨567, true, (108967/1000000)⟩, ⟨467, true, (106657/1000000)⟩, ⟨157, true, (53247/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [62, 6, 59], ⟨146, true, (292657/1000000)⟩⟩, ⟨.polynomial 67, [23, 43], ⟨357, true, (169601/1000000)⟩⟩, ⟨.polynomial 68, [22, 26], ⟨149, true, (4287/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [57, 73, 81, 32, 56, 52], ⟨56, false, (590977/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 9, 12, 80, 78, 64, 24], ⟨179, true, (15967/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [53, 37, 7, 81, 22, 77], ⟨79, true, (120217/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [54, 38, 8, 82, 58, 49, 74], ⟨347, false, (305789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [55, 39, 9, 83, 57, 49], ⟨378, false, (17547/40000)⟩⟩]
def state50 : List Endpoint := [⟨378, false, (17547/40000)⟩, ⟨347, false, (305789/500000)⟩, ⟨79, true, (120217/1000000)⟩, ⟨179, true, (15967/125000)⟩, ⟨56, false, (590977/1000000)⟩, ⟨149, true, (4287/31250)⟩, ⟨357, true, (169601/1000000)⟩, ⟨146, true, (292657/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [56, 40, 10, 84, 56], ⟨578, false, (483567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 64, 3, 17, 84, 23, 25], ⟨578, true, (236699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [35, 66, 83, 18, 82, 21], ⟨689, true, (145377/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 22, 5, 13, 37, 75, 74], ⟨457, true, (134919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 11, 40, 82, 48, 81], ⟨346, true, (5581/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 12, 41, 83, 57, 52], ⟨169, false, (15283/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [7, 20, 81, 1, 49, 85, 29], ⟨126, true, (10391/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [7, 71, 45, 82, 57, 6], ⟨568, false, (189119/500000)⟩⟩]
def state51 : List Endpoint := [⟨568, false, (189119/500000)⟩, ⟨126, true, (10391/50000)⟩, ⟨169, false, (15283/31250)⟩, ⟨346, true, (5581/50000)⟩, ⟨457, true, (134919/1000000)⟩, ⟨689, true, (145377/1000000)⟩, ⟨578, true, (236699/1000000)⟩, ⟨578, false, (483567/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨568, false, (189119/500000)⟩, ⟨126, true, (10391/50000)⟩, ⟨169, false, (15283/31250)⟩, ⟨346, true, (5581/50000)⟩, ⟨457, true, (134919/1000000)⟩, ⟨689, true, (145377/1000000)⟩, ⟨578, true, (236699/1000000)⟩, ⟨79, true, (120217/1000000)⟩, ⟨179, true, (15967/125000)⟩, ⟨149, true, (4287/31250)⟩, ⟨357, true, (169601/1000000)⟩, ⟨138, true, (373687/1000000)⟩, ⟨78, true, (37491/125000)⟩, ⟨18, true, (171999/500000)⟩, ⟨37, true, (25421/125000)⟩, ⟨467, true, (106657/1000000)⟩, ⟨157, true, (53247/500000)⟩, ⟨789, true, (80617/500000)⟩, ⟨137, true, (70671/500000)⟩, ⟨59, true, (1089/8000)⟩, ⟨489, true, (143343/1000000)⟩, ⟨148, true, (33447/100000)⟩, ⟨378, true, (313919/1000000)⟩, ⟨368, true, (127919/1000000)⟩, ⟨234, true, (113759/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (25171219419/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 10, 11, 13, 14, 16, 18, 19, 20, 22, 23, 27, 28, 33, 34, 37, 38, 46, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [2, 37, 8, 41, 21, 43, 20], ⟨478, true, (148491/1000000)⟩⟩, ⟨.polynomial 41, [15, 8, 48], ⟨39, true, (83317/200000)⟩⟩, ⟨.polynomial 42, [60, 59, 6], ⟨45, true, (320919/1000000)⟩⟩, ⟨.polynomial 0, [37, 60, 9], ⟨78, false, (136699/250000)⟩⟩, ⟨.polynomial 46, [7, 53, 19], ⟨347, true, (311277/1000000)⟩⟩, ⟨.polynomial 49, [23, 52, 13], ⟨139, true, (181039/500000)⟩⟩, ⟨.polynomial 51, [29, 54, 11], ⟨389, true, (45787/125000)⟩⟩, ⟨.polynomial 52, [51, 6, 46], ⟨148, true, (334491/1000000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (334491/1000000)⟩, ⟨389, true, (45787/125000)⟩, ⟨139, true, (181039/500000)⟩, ⟨347, true, (311277/1000000)⟩, ⟨78, false, (136699/250000)⟩, ⟨45, true, (320919/1000000)⟩, ⟨39, true, (83317/200000)⟩, ⟨478, true, (148491/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 53, [24, 14, 47], ⟨158, true, (436193/1000000)⟩⟩, ⟨.polynomial 54, [50, 17, 46], ⟨169, true, (39217/125000)⟩⟩, ⟨.polynomial 56, [66, 65, 29, 23, 43], ⟨15, true, (127061/1000000)⟩⟩, ⟨.polynomial 57, [57, 20, 56, 3, 36], ⟨489, true, (17919/125000)⟩⟩, ⟨.polynomial 58, [9, 54, 1, 57, 37], ⟨59, true, (2723/20000)⟩⟩, ⟨.polynomial 59, [59, 55, 58, 4, 38], ⟨589, true, (160833/1000000)⟩⟩, ⟨.polynomial 61, [70, 52, 68, 20, 10], ⟨568, true, (79147/500000)⟩⟩, ⟨.polynomial 69, [69, 32, 68, 53, 11], ⟨689, true, (145459/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (145459/1000000)⟩, ⟨568, true, (79147/500000)⟩, ⟨589, true, (160833/1000000)⟩, ⟨59, true, (2723/20000)⟩, ⟨489, true, (17919/125000)⟩, ⟨15, true, (127061/1000000)⟩, ⟨169, true, (39217/125000)⟩, ⟨158, true, (436193/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 62, [55, 75, 38, 5, 27, 73, 50], ⟨137, true, (1767/12500)⟩⟩, ⟨.polynomial 14, [39, 4, 10, 74, 64, 73, 53], ⟨789, true, (10079/62500)⟩⟩, ⟨.polynomial 15, [8, 42, 66, 70, 12, 69, 49], ⟨136, true, (76387/500000)⟩⟩, ⟨.polynomial 18, [59, 17, 73, 13, 32, 67, 46], ⟨16, true, (79019/500000)⟩⟩, ⟨.polynomial 63, [58, 18, 32, 68, 74, 67, 47], ⟨67, true, (28489/250000)⟩⟩, ⟨.polynomial 20, [24, 60, 70, 13, 16, 61, 49], ⟨467, true, (21333/200000)⟩⟩, ⟨.polynomial 65, [81, 60, 32, 76, 79, 45, 22], ⟨37, true, (203393/1000000)⟩⟩, ⟨.polynomial 27, [3, 77, 63], ⟨18, true, (172019/500000)⟩⟩]
def state54 : List Endpoint := [⟨18, true, (172019/500000)⟩, ⟨37, true, (203393/1000000)⟩, ⟨467, true, (21333/200000)⟩, ⟨67, true, (28489/250000)⟩, ⟨16, true, (79019/500000)⟩, ⟨136, true, (76387/500000)⟩, ⟨789, true, (10079/62500)⟩, ⟨137, true, (1767/12500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [3, 78, 62], ⟨78, true, (74989/250000)⟩⟩, ⟨.polynomial 70, [79, 58, 9], ⟨69, false, (159509/250000)⟩⟩, ⟨.polynomial 30, [7, 49, 66], ⟨138, true, (373693/1000000)⟩⟩, ⟨.polynomial 71, [10, 74, 35], ⟨139, true, (22631/62500)⟩⟩, ⟨.polynomial 31, [72, 6, 69], ⟨146, true, (58533/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [63, 35, 4, 86, 16, 82], ⟨79, true, (12023/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 36, 5, 87, 65, 59], ⟨378, false, (219337/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [65, 37, 6, 88, 65], ⟨578, false, (483539/1000000)⟩⟩]
def state55 : List Endpoint := [⟨578, false, (483539/1000000)⟩, ⟨378, false, (219337/500000)⟩, ⟨79, true, (12023/100000)⟩, ⟨146, true, (58533/200000)⟩, ⟨139, true, (22631/62500)⟩, ⟨138, true, (373693/1000000)⟩, ⟨69, false, (159509/250000)⟩, ⟨78, true, (74989/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨578, false, (483539/1000000)⟩, ⟨378, false, (219337/500000)⟩, ⟨79, true, (12023/100000)⟩, ⟨146, true, (58533/200000)⟩, ⟨139, true, (22631/62500)⟩, ⟨138, true, (373693/1000000)⟩, ⟨69, false, (159509/250000)⟩, ⟨78, true, (74989/250000)⟩, ⟨18, true, (172019/500000)⟩, ⟨37, true, (203393/1000000)⟩, ⟨467, true, (21333/200000)⟩, ⟨67, true, (28489/250000)⟩, ⟨789, true, (10079/62500)⟩, ⟨568, true, (79147/500000)⟩, ⟨589, true, (160833/1000000)⟩, ⟨59, true, (2723/20000)⟩, ⟨489, true, (17919/125000)⟩, ⟨148, true, (334491/1000000)⟩, ⟨45, true, (320919/1000000)⟩, ⟨126, true, (10391/50000)⟩, ⟨179, true, (15967/125000)⟩, ⟨357, true, (169601/1000000)⟩, ⟨378, true, (313919/1000000)⟩, ⟨368, true, (127919/1000000)⟩, ⟨234, true, (113759/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (234111/500000)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨138, false, (16574854604541/25100000000000)⟩, ⟨358, false, (59022891/125500000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 19, 20, 24, 29, 33, 40, 42, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 34, 2, 11, 52, 13, 14], ⟨578, true, (236831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [33, 13, 3, 8, 19, 44, 43], ⟨457, true, (67467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [33, 5, 21, 50, 26, 49], ⟨346, true, (111621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [34, 6, 22, 51, 33, 29], ⟨169, false, (97811/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [5, 39, 27, 50, 33, 4], ⟨568, false, (189111/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [1, 39, 25, 43, 22, 45, 21], ⟨478, true, (148497/1000000)⟩⟩, ⟨.polynomial 41, [15, 8, 50], ⟨39, true, (416623/1000000)⟩⟩, ⟨.polynomial 42, [61, 60, 5], ⟨45, true, (160467/500000)⟩⟩]
def state56 : List Endpoint := [⟨45, true, (160467/500000)⟩, ⟨39, true, (416623/1000000)⟩, ⟨478, true, (148497/1000000)⟩, ⟨568, false, (189111/500000)⟩, ⟨169, false, (97811/200000)⟩, ⟨346, true, (111621/1000000)⟩, ⟨457, true, (67467/500000)⟩, ⟨578, true, (236831/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 46, [5, 54, 18], ⟨347, true, (155643/500000)⟩⟩, ⟨.polynomial 52, [50, 3, 45], ⟨148, true, (334497/1000000)⟩⟩, ⟨.polynomial 56, [62, 61, 25, 18, 42], ⟨15, true, (127077/1000000)⟩⟩, ⟨.polynomial 58, [3, 50, 0, 53, 36], ⟨59, true, (851/6250)⟩⟩, ⟨.polynomial 62, [48, 67, 34, 1, 17, 65, 45], ⟨137, true, (70683/500000)⟩⟩, ⟨.polynomial 18, [50, 6, 63, 17, 21, 58, 40], ⟨16, true, (39513/250000)⟩⟩, ⟨.polynomial 63, [49, 7, 21, 59, 64, 58, 41], ⟨67, true, (22793/200000)⟩⟩, ⟨.polynomial 20, [12, 51, 61, 5, 6, 52, 43], ⟨467, true, (26667/250000)⟩⟩]
def state57 : List Endpoint := [⟨467, true, (26667/250000)⟩, ⟨67, true, (22793/200000)⟩, ⟨16, true, (39513/250000)⟩, ⟨137, true, (70683/500000)⟩, ⟨59, true, (851/6250)⟩, ⟨15, true, (127077/1000000)⟩, ⟨148, true, (334497/1000000)⟩, ⟨347, true, (155643/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨467, true, (26667/250000)⟩, ⟨67, true, (22793/200000)⟩, ⟨16, true, (39513/250000)⟩, ⟨137, true, (70683/500000)⟩, ⟨59, true, (851/6250)⟩, ⟨568, false, (189111/500000)⟩, ⟨346, true, (111621/1000000)⟩, ⟨578, true, (236831/1000000)⟩, ⟨179, true, (15967/125000)⟩, ⟨357, true, (169601/1000000)⟩, ⟨368, true, (127919/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (16582210904541/25100000000000)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 11, 13, 15, 36, 37, 39, 41, 43, 49, 51, 53, 54, 57, 60, 61, 63, 65, 66, 68, 69, 71] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [25, 14, 9, 22, 24, 10, 5], ⟨37, true, (101701/500000)⟩⟩, ⟨.polynomial 27, [3, 23, 16], ⟨18, true, (86013/250000)⟩⟩, ⟨.polynomial 66, [3, 24, 16], ⟨78, true, (59993/200000)⟩⟩, ⟨.polynomial 71, [6, 21, 11], ⟨139, true, (181051/500000)⟩⟩, ⟨.polynomial 31, [21, 4, 20], ⟨146, true, (73167/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [18, 12, 2, 29, 9, 26], ⟨79, true, (60117/500000)⟩⟩, ⟨.polynomial 41, [5, 0, 24], ⟨39, true, (104159/250000)⟩⟩, ⟨.polynomial 18, [22, 0, 29, 3, 5, 26, 19], ⟨16, true, (19757/125000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (19757/125000)⟩, ⟨39, true, (104159/250000)⟩, ⟨79, true, (60117/500000)⟩, ⟨146, true, (73167/250000)⟩, ⟨139, true, (181051/500000)⟩, ⟨78, true, (59993/200000)⟩, ⟨18, true, (86013/250000)⟩, ⟨37, true, (101701/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [22, 1, 5, 27, 30, 26, 20], ⟨67, true, (7123/62500)⟩⟩, ⟨.polynomial 27, [1, 31, 24], ⟨18, true, (43007/125000)⟩⟩, ⟨.polynomial 66, [1, 32, 24], ⟨78, true, (4687/15625)⟩⟩]
def state59 : List Endpoint := [⟨78, true, (4687/15625)⟩, ⟨18, true, (43007/125000)⟩, ⟨67, true, (7123/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-43007/125000),[])]
def factor2 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-111621/1000000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-73167/250000),[])]
def factor5 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-4687/15625),[])]
def factor7 : Polynomial := [(1,[5]),(-1,[3])]
def factor8 : Polynomial := [(1,[2]),(-1,[4])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor13 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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
  · have he := hb (⟨18, true, (43007/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((43007/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (111621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((111621/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (73167/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((73167/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (4687/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((4687/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(532439/1000000)), ((31/251),(31657/55000)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((103047/250000),(416949/500000)), ((43301/200000),(583827/1000000)), ((31/251),(116463/200000)), ((423473/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(23253/50000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(532439/1000000)), ((31/251),(31657/55000)), ((105881/200000),(220/251)), ((133329/250000),(220/251)), ((265889/500000),(220/251)), ((133329/250000),(220/251)), ((203229/500000),(1049/1250)), ((8659/40000),(583827/1000000)), ((31/251),(295351/500000)), ((423473/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(116671/250000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(116671/250000)⟩, ⟨1,0,false,(532439/1000000)⟩, ⟨2,3,true,(133329/250000)⟩, ⟨3,6,false,(1049/1250)⟩, ⟨4,7,false,(583827/1000000)⟩, ⟨5,7,true,(8659/40000)⟩, ⟨6,9,true,(423473/1000000)⟩, ⟨7,5,true,(133329/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(532439/1000000)), ((31/251),(31657/55000)), ((133329/250000),(220/251)), ((267153/500000),(220/251)), ((133329/250000),(220/251)), ((133329/250000),(220/251)), ((82193/200000),(417173/500000)), ((8659/40000),(583827/1000000)), ((31/251),(291769/500000)), ((423473/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(232847/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,2,true,(265889/500000)⟩, ⟨9,4,true,(133329/250000)⟩, ⟨10,6,true,(82193/200000)⟩, ⟨11,8,false,(291769/500000)⟩, ⟨12,2,true,(133329/250000)⟩, ⟨0,11,false,(232847/500000)⟩, ⟨13,3,true,(267153/500000)⟩, ⟨3,6,false,(417173/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(532439/1000000)), ((31/251),(31657/55000)), ((267153/500000),(220/251)), ((26747/50000),(220/251)), ((267153/500000),(220/251)), ((267153/500000),(220/251)), ((411711/1000000),(417173/500000)), ((43301/200000),(583827/1000000)), ((31/251),(72849/125000)), ((423473/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(23253/50000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨5,7,true,(43301/200000)⟩, ⟨7,5,true,(267153/500000)⟩, ⟨9,4,true,(267153/500000)⟩, ⟨10,6,true,(411711/1000000)⟩, ⟨11,8,false,(72849/125000)⟩, ⟨12,2,true,(267153/500000)⟩, ⟨0,11,false,(23253/50000)⟩, ⟨13,3,true,(26747/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,6,false,(416949/500000)⟩, ⟨7,5,true,(26747/50000)⟩, ⟨9,4,true,(26747/50000)⟩, ⟨10,6,true,(103047/250000)⟩, ⟨11,8,false,(116463/200000)⟩, ⟨12,2,true,(26747/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmp
