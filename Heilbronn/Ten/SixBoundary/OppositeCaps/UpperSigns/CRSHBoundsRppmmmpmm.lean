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

/-! The scalar contradiction of the CR/SH route BoundsRppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmm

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

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht3 (by rfl)
  let tb16 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht11 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,5,7) true) :=
    Plucker.infer_sound (p := ⟨3,0,5,7,9⟩) ht20
      (by decide : Plucker.infer ⟨3,0,5,7,9⟩ tb20 = some (Bracket.fact (3,5,7) true))
  let tb21 := (Bracket.fact (3,5,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (11991/25000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,9) true (3262110413/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((3262110413/3937562500))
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
    cap_seed hs (2,5,8) false (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((1303301971/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (13009/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13009/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (271723029/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-271723029/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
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
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 65, 78, 73, 16], ⟨37, true, (173293/1000000)⟩⟩, ⟨.polynomial 1, [74, 65, 72, 66, 17], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [59, 49, 58, 52, 9], ⟨136, true, (4369/40000)⟩⟩, ⟨.polynomial 3, [75, 44, 74, 45, 22], ⟨589, true, (54621/500000)⟩⟩, ⟨.polynomial 4, [62, 37, 56, 45, 6], ⟨359, true, (24821/200000)⟩⟩, ⟨.polynomial 5, [62, 38, 55, 48, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [63, 34, 57, 45, 7], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [81, 3, 71, 49, 23], ⟨489, true, (108409/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (108409/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (24821/200000)⟩, ⟨589, true, (54621/500000)⟩, ⟨136, true, (4369/40000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (173293/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 38, 74, 42, 23], ⟨568, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [77, 5, 73, 42, 9], ⟨59, true, (108263/1000000)⟩⟩, ⟨.polynomial 10, [56, 0, 54, 83, 55, 82, 32], ⟨789, true, (137701/1000000)⟩⟩, ⟨.polynomial 11, [41, 94, 77, 72, 80, 71, 22], ⟨16, true, (34237/250000)⟩⟩, ⟨.polynomial 12, [85, 56, 77, 7, 84, 57, 32], ⟨578, true, (18633/125000)⟩⟩, ⟨.polynomial 13, [52, 57, 41, 66, 51, 58, 16], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [97, 5, 74, 86, 95, 56, 24], ⟨46, true, (22701/200000)⟩⟩, ⟨.polynomial 15, [71, 41, 62, 53, 68, 45, 19], ⟨469, true, (112813/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (112813/1000000)⟩, ⟨46, true, (22701/200000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨578, true, (18633/125000)⟩, ⟨16, true, (34237/250000)⟩, ⟨789, true, (137701/1000000)⟩, ⟨59, true, (108263/1000000)⟩, ⟨568, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 40, 12, 83, 6, 41, 29], ⟨567, true, (48357/500000)⟩⟩, ⟨.polynomial 17, [75, 44, 60, 62, 74, 49, 23], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 18, [40, 17, 91], ⟨357, false, (305101/500000)⟩⟩, ⟨.polynomial 19, [4, 85, 55], ⟨48, true, (59901/200000)⟩⟩, ⟨.polynomial 20, [36, 86, 11], ⟨56, false, (331661/500000)⟩⟩, ⟨.polynomial 21, [94, 37, 8], ⟨78, false, (634431/1000000)⟩⟩, ⟨.polynomial 22, [10, 88, 52], ⟨18, true, (80737/250000)⟩⟩, ⟨.polynomial 23, [79, 70, 7], ⟨349, true, (298813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (298813/1000000)⟩, ⟨18, true, (80737/250000)⟩, ⟨78, false, (634431/1000000)⟩, ⟨56, false, (331661/500000)⟩, ⟨48, true, (59901/200000)⟩, ⟨357, false, (305101/500000)⟩, ⟨479, true, (19969/200000)⟩, ⟨567, true, (48357/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 72, 54], ⟨138, true, (11809/40000)⟩⟩, ⟨.polynomial 25, [64, 11, 53], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 26, [61, 13, 54], ⟨158, true, (41883/125000)⟩⟩, ⟨.polynomial 27, [73, 5], ⟨38, true, (105973/1000000)⟩⟩, ⟨.polynomial 28, [74, 9], ⟨358, true, (112581/1000000)⟩⟩, ⟨.polynomial 29, [84, 38], ⟨357, true, (9197/62500)⟩⟩, ⟨.polynomial 30, [93], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 31, [88], ⟨145, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (9197/62500)⟩, ⟨358, true, (112581/1000000)⟩, ⟨38, true, (105973/1000000)⟩, ⟨158, true, (41883/125000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (11809/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [54, 2, 105, 31, 12, 86, 74], ⟨478, true, (127669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [53, 78, 31, 32, 105, 4, 29], ⟨578, true, (34889/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 70, 100, 19, 118, 97, 96], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [52, 71, 101, 20, 53, 36], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [15, 19, 103, 109, 104, 69, 65], ⟨179, true, (119077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [53, 3, 102, 110, 53], ⟨78, false, (12181/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [54, 4, 103, 111, 28, 102], ⟨79, true, (54049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [55, 5, 104, 112, 62, 48, 93], ⟨347, false, (313561/500000)⟩⟩]
def state4 : List Endpoint := [⟨347, false, (313561/500000)⟩, ⟨79, true, (54049/500000)⟩, ⟨78, false, (12181/20000)⟩, ⟨179, true, (119077/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (34889/200000)⟩, ⟨478, true, (127669/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, false, (313561/500000)⟩, ⟨79, true, (54049/500000)⟩, ⟨78, false, (12181/20000)⟩, ⟨179, true, (119077/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (34889/200000)⟩, ⟨478, true, (127669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (112581/1000000)⟩, ⟨38, true, (105973/1000000)⟩, ⟨158, true, (41883/125000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (11809/40000)⟩, ⟨349, true, (298813/1000000)⟩, ⟨18, true, (80737/250000)⟩, ⟨479, true, (19969/200000)⟩, ⟨16, true, (34237/250000)⟩, ⟨789, true, (137701/1000000)⟩, ⟨59, true, (108263/1000000)⟩, ⟨489, true, (108409/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (24821/200000)⟩, ⟨589, true, (54621/500000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 22, 28, 29, 30, 32, 33, 34, 35, 36, 40, 41, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 68, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 92, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 110, 112, 113, 115, 116, 117, 119, 120, 122, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [39, 6, 74, 80, 43, 10], ⟨357, false, (492549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [40, 7, 75, 81, 43, 30], ⟨378, false, (30011/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [40, 50, 77, 20, 79, 38], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [41, 51, 78, 21, 86, 61, 60], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [42, 52, 79, 22, 83, 16], ⟨568, true, (127097/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [43, 53, 80, 23, 42, 31], ⟨169, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 51, 7, 82, 89, 2, 62], ⟨457, true, (124131/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [4, 52, 8, 83, 86, 2, 32], ⟨578, true, (196077/1000000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (196077/1000000)⟩, ⟨457, true, (124131/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨568, true, (127097/1000000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (30011/62500)⟩, ⟨357, false, (492549/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [10, 54, 83, 84, 91, 1, 65], ⟨456, true, (25231/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [11, 55, 84, 85, 82, 28], ⟨689, true, (63499/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [44, 62, 80, 81, 96, 92, 26], ⟨16, true, (151611/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 63, 81, 82, 96, 92, 85], ⟨67, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [43, 66, 34, 78, 100, 99, 98], ⟨27, true, (51951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 67, 35, 79, 37, 69, 63], ⟨579, true, (963/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [14, 67, 77, 81, 102, 101, 1], ⟨26, true, (106409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [15, 68, 78, 82, 83, 37], ⟨136, true, (120739/1000000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (120739/1000000)⟩, ⟨26, true, (106409/1000000)⟩, ⟨579, true, (963/10000)⟩, ⟨27, true, (51951/500000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨16, true, (151611/1000000)⟩, ⟨689, true, (63499/500000)⟩, ⟨456, true, (25231/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [14, 62, 78, 79, 31, 33, 37], ⟨469, true, (140039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [21, 66, 70, 71, 104, 103, 2], ⟨27, true, (53047/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 65, 25, 72, 86, 32], ⟨137, true, (122177/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [13, 64, 22, 68, 32, 71, 40], ⟨478, true, (128899/1000000)⟩⟩, ⟨.polynomial 32, [101, 100, 13], ⟨45, true, (310131/1000000)⟩⟩, ⟨.polynomial 33, [60, 101, 13], ⟨78, false, (293709/500000)⟩⟩, ⟨.polynomial 34, [11, 97, 70], ⟨18, true, (337611/1000000)⟩⟩, ⟨.polynomial 35, [11, 98, 69], ⟨78, true, (305209/1000000)⟩⟩]
def state7 : List Endpoint := [⟨78, true, (305209/1000000)⟩, ⟨18, true, (337611/1000000)⟩, ⟨78, false, (293709/500000)⟩, ⟨45, true, (310131/1000000)⟩, ⟨478, true, (128899/1000000)⟩, ⟨137, true, (122177/1000000)⟩, ⟨27, true, (53047/500000)⟩, ⟨469, true, (140039/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨78, true, (305209/1000000)⟩, ⟨18, true, (337611/1000000)⟩, ⟨78, false, (293709/500000)⟩, ⟨45, true, (310131/1000000)⟩, ⟨478, true, (128899/1000000)⟩, ⟨137, true, (122177/1000000)⟩, ⟨27, true, (53047/500000)⟩, ⟨469, true, (140039/1000000)⟩, ⟨136, true, (120739/1000000)⟩, ⟨26, true, (106409/1000000)⟩, ⟨579, true, (963/10000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨689, true, (63499/500000)⟩, ⟨456, true, (25231/200000)⟩, ⟨578, true, (196077/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492549/1000000)⟩, ⟨179, true, (119077/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (105973/1000000)⟩, ⟨789, true, (137701/1000000)⟩, ⟨59, true, (108263/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 23, 27, 28, 29, 32, 33, 35, 43, 44, 47, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [20, 67, 63], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 37, [64, 58, 8], ⟨349, true, (326039/1000000)⟩⟩, ⟨.polynomial 38, [10, 60, 47], ⟨138, true, (306739/1000000)⟩⟩, ⟨.polynomial 39, [8, 58, 21], ⟨139, true, (167127/500000)⟩⟩, ⟨.polynomial 40, [62, 61, 16], ⟨389, true, (156499/500000)⟩⟩, ⟨.polynomial 41, [55, 9, 49], ⟨148, true, (314899/1000000)⟩⟩, ⟨.polynomial 42, [54, 20, 50], ⟨158, true, (382077/1000000)⟩⟩, ⟨.polynomial 43, [53, 25, 49], ⟨169, true, (305077/1000000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (305077/1000000)⟩, ⟨158, true, (382077/1000000)⟩, ⟨148, true, (314899/1000000)⟩, ⟨389, true, (156499/500000)⟩, ⟨139, true, (167127/500000)⟩, ⟨138, true, (306739/1000000)⟩, ⟨349, true, (326039/1000000)⟩, ⟨234, true, (75493/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [52, 26, 32], ⟨189, true, (174889/500000)⟩⟩, ⟨.polynomial 0, [86, 9, 32, 83, 45], ⟨37, true, (95011/500000)⟩⟩, ⟨.polynomial 45, [83, 81, 35, 11, 45], ⟨15, true, (115337/1000000)⟩⟩, ⟨.polynomial 1, [85, 80, 36, 11, 47], ⟨79, true, (22267/200000)⟩⟩, ⟨.polynomial 46, [65, 38, 64, 6, 33], ⟨489, true, (8127/62500)⟩⟩, ⟨.polynomial 47, [16, 60, 2, 65, 34], ⟨59, true, (32327/250000)⟩⟩, ⟨.polynomial 4, [79, 61, 74, 66, 35], ⟨359, true, (194529/1000000)⟩⟩, ⟨.polynomial 48, [68, 62, 67, 8, 36], ⟨589, true, (72193/500000)⟩⟩]
def state9 : List Endpoint := [⟨589, true, (72193/500000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨59, true, (32327/250000)⟩, ⟨489, true, (8127/62500)⟩, ⟨79, true, (22267/200000)⟩, ⟨15, true, (115337/1000000)⟩, ⟨37, true, (95011/500000)⟩, ⟨189, true, (174889/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [94, 80, 92, 38, 50], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 5, [81, 64, 13, 71, 46], ⟨149, true, (24147/200000)⟩⟩, ⟨.polynomial 50, [91, 61, 88, 32, 20], ⟨568, true, (35229/250000)⟩⟩, ⟨.polynomial 51, [81, 5, 74, 22, 17, 93, 59], ⟨479, true, (108661/1000000)⟩⟩, ⟨.polynomial 52, [64, 97, 76, 9, 17, 94, 56], ⟨137, true, (61867/500000)⟩⟩, ⟨.polynomial 10, [77, 7, 16, 95, 76, 94, 61], ⟨789, true, (148007/1000000)⟩⟩, ⟨.polynomial 53, [73, 77, 68, 20, 72, 79, 49], ⟨467, true, (94083/1000000)⟩⟩, ⟨.polynomial 54, [24, 33, 14, 97, 94, 37, 58], ⟨157, true, (9501/100000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (9501/100000)⟩, ⟨467, true, (94083/1000000)⟩, ⟨789, true, (148007/1000000)⟩, ⟨137, true, (61867/500000)⟩, ⟨479, true, (108661/1000000)⟩, ⟨568, true, (35229/250000)⟩, ⟨149, true, (24147/200000)⟩, ⟨13, true, (81223/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [103, 5, 91, 97, 33, 77, 56], ⟨46, true, (14917/125000)⟩⟩, ⟨.polynomial 16, [98, 67, 9, 36, 11, 68, 60], ⟨567, true, (53497/500000)⟩⟩, ⟨.polynomial 20, [62, 96, 7], ⟨56, false, (642579/1000000)⟩⟩, ⟨.polynomial 55, [90, 86, 4], ⟨347, true, (280083/1000000)⟩⟩, ⟨.polynomial 56, [78, 5, 74], ⟨146, true, (280083/1000000)⟩⟩, ⟨.polynomial 28, [85, 46], ⟨358, true, (36167/250000)⟩⟩, ⟨.polynomial 30, [29], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [69, 86, 19, 21, 104, 1, 15], ⟨578, true, (102661/500000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (102661/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨358, true, (36167/250000)⟩, ⟨146, true, (280083/1000000)⟩, ⟨347, true, (280083/1000000)⟩, ⟨56, false, (642579/1000000)⟩, ⟨567, true, (53497/500000)⟩, ⟨46, true, (14917/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [69, 81, 102, 7, 112, 31, 100], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 7, 44, 107, 104, 80, 25], ⟨179, true, (123693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [70, 2, 34, 108, 70], ⟨78, false, (578173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [71, 3, 35, 109, 21, 104], ⟨79, true, (118663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [72, 4, 36, 110, 77, 67, 97], ⟨347, false, (3853/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [73, 5, 37, 111, 76, 65], ⟨378, false, (477827/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 80, 2, 49, 41, 51, 90], ⟨457, true, (26041/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [55, 81, 3, 50, 112, 20, 23], ⟨578, true, (22087/100000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (22087/100000)⟩, ⟨457, true, (26041/200000)⟩, ⟨378, false, (477827/1000000)⟩, ⟨347, false, (3853/6250)⟩, ⟨79, true, (118663/1000000)⟩, ⟨78, false, (578173/1000000)⟩, ⟨179, true, (123693/1000000)⟩, ⟨236, true, (118809/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, true, (22087/100000)⟩, ⟨457, true, (26041/200000)⟩, ⟨378, false, (477827/1000000)⟩, ⟨347, false, (3853/6250)⟩, ⟨78, false, (578173/1000000)⟩, ⟨179, true, (123693/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨146, true, (280083/1000000)⟩, ⟨347, true, (280083/1000000)⟩, ⟨157, true, (9501/100000)⟩, ⟨467, true, (94083/1000000)⟩, ⟨789, true, (148007/1000000)⟩, ⟨137, true, (61867/500000)⟩, ⟨479, true, (108661/1000000)⟩, ⟨149, true, (24147/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨59, true, (32327/250000)⟩, ⟨489, true, (8127/62500)⟩, ⟨148, true, (314899/1000000)⟩, ⟨349, true, (326039/1000000)⟩, ⟨78, true, (305209/1000000)⟩, ⟨18, true, (337611/1000000)⟩, ⟨45, true, (310131/1000000)⟩, ⟨27, true, (53047/500000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 34, 38, 40, 41, 43, 46, 51, 55, 59, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 45, 68, 26, 24, 1, 53], ⟨456, true, (13391/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [5, 46, 69, 27, 68, 13], ⟨689, true, (67719/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 52, 66, 67, 27, 75, 24], ⟨67, true, (124747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 54, 16, 12, 20, 55, 52], ⟨579, true, (25943/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [7, 15, 63, 65, 82, 81, 29], ⟨26, true, (106971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [8, 16, 64, 66, 67, 18], ⟨136, true, (771/6250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [8, 51, 64, 65, 22, 76, 29], ⟨16, true, (1233/8000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [9, 52, 65, 66, 28, 21, 26], ⟨469, true, (19391/125000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (19391/125000)⟩, ⟨16, true, (1233/8000)⟩, ⟨136, true, (771/6250)⟩, ⟨26, true, (106971/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨67, true, (124747/1000000)⟩, ⟨689, true, (67719/500000)⟩, ⟨456, true, (13391/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [36, 56, 19, 59, 85, 84, 3], ⟨27, true, (106173/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [36, 53, 14, 57, 29, 59, 28], ⟨478, true, (67509/500000)⟩⟩, ⟨.polynomial 32, [83, 82, 11], ⟨45, true, (63241/200000)⟩⟩, ⟨.polynomial 33, [50, 83, 11], ⟨78, false, (4501/8000)⟩⟩, ⟨.polynomial 34, [5, 80, 59], ⟨18, true, (2721/8000)⟩⟩, ⟨.polynomial 35, [10, 81, 58], ⟨78, true, (310747/1000000)⟩⟩, ⟨.polynomial 36, [20, 79, 75], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 37, [76, 72, 7], ⟨349, true, (42641/125000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (42641/125000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (310747/1000000)⟩, ⟨18, true, (2721/8000)⟩, ⟨78, false, (4501/8000)⟩, ⟨45, true, (63241/200000)⟩, ⟨478, true, (67509/500000)⟩, ⟨27, true, (106173/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [10, 74, 63], ⟨138, true, (3867/12500)⟩⟩, ⟨.polynomial 39, [30, 72, 22], ⟨139, true, (340427/1000000)⟩⟩, ⟨.polynomial 40, [76, 75, 16], ⟨389, true, (160719/500000)⟩⟩, ⟨.polynomial 41, [70, 9, 65], ⟨148, true, (160509/500000)⟩⟩, ⟨.polynomial 42, [30, 20, 66], ⟨158, true, (5111/12500)⟩⟩, ⟨.polynomial 43, [69, 26, 65], ⟨169, true, (309693/1000000)⟩⟩, ⟨.polynomial 44, [68, 27, 34], ⟨189, true, (3647/10000)⟩⟩, ⟨.polynomial 45, [94, 92, 41, 10, 61], ⟨15, true, (61907/500000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (61907/500000)⟩, ⟨189, true, (3647/10000)⟩, ⟨169, true, (309693/1000000)⟩, ⟨158, true, (5111/12500)⟩, ⟨148, true, (160509/500000)⟩, ⟨389, true, (160719/500000)⟩, ⟨139, true, (340427/1000000)⟩, ⟨138, true, (3867/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [77, 39, 76, 4, 53], ⟨489, true, (67129/500000)⟩⟩, ⟨.polynomial 47, [14, 74, 1, 77, 54], ⟨59, true, (133731/1000000)⟩⟩, ⟨.polynomial 48, [79, 75, 78, 5, 55], ⟨589, true, (38133/250000)⟩⟩, ⟨.polynomial 49, [103, 89, 101, 34, 64], ⟨13, true, (84879/500000)⟩⟩, ⟨.polynomial 5, [90, 77, 10, 82, 60], ⟨149, true, (24321/200000)⟩⟩, ⟨.polynomial 50, [100, 74, 97, 29, 17], ⟨568, true, (18903/125000)⟩⟩, ⟨.polynomial 57, [98, 42, 97, 75, 18], ⟨689, true, (6959/50000)⟩⟩, ⟨.polynomial 52, [77, 106, 87, 7, 14, 103, 70], ⟨137, true, (126711/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (126711/1000000)⟩, ⟨689, true, (6959/50000)⟩, ⟨568, true, (18903/125000)⟩, ⟨149, true, (24321/200000)⟩, ⟨13, true, (84879/500000)⟩, ⟨589, true, (38133/250000)⟩, ⟨59, true, (133731/1000000)⟩, ⟨489, true, (67129/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨137, true, (126711/1000000)⟩, ⟨689, true, (6959/50000)⟩, ⟨568, true, (18903/125000)⟩, ⟨149, true, (24321/200000)⟩, ⟨13, true, (84879/500000)⟩, ⟨589, true, (38133/250000)⟩, ⟨59, true, (133731/1000000)⟩, ⟨489, true, (67129/500000)⟩, ⟨189, true, (3647/10000)⟩, ⟨169, true, (309693/1000000)⟩, ⟨148, true, (160509/500000)⟩, ⟨389, true, (160719/500000)⟩, ⟨349, true, (42641/125000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (310747/1000000)⟩, ⟨18, true, (2721/8000)⟩, ⟨78, false, (4501/8000)⟩, ⟨45, true, (63241/200000)⟩, ⟨27, true, (106173/1000000)⟩, ⟨26, true, (106971/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨67, true, (124747/1000000)⟩, ⟨456, true, (13391/100000)⟩, ⟨578, true, (22087/100000)⟩, ⟨179, true, (123693/1000000)⟩, ⟨146, true, (280083/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21, 23, 27, 28, 29, 31, 32, 37, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 10, [55, 6, 11, 71, 54, 70, 41], ⟨789, true, (15031/100000)⟩⟩, ⟨.polynomial 53, [26, 55, 48, 13, 51, 57, 30], ⟨467, true, (96263/1000000)⟩⟩, ⟨.polynomial 54, [17, 22, 10, 73, 70, 25, 39], ⟨157, true, (64/625)⟩⟩, ⟨.polynomial 14, [79, 5, 67, 73, 22, 55, 37], ⟨46, true, (121549/1000000)⟩⟩, ⟨.polynomial 16, [74, 47, 9, 25, 10, 48, 41], ⟨567, true, (21907/200000)⟩⟩, ⟨.polynomial 17, [67, 29, 58, 59, 66, 25, 36], ⟨479, true, (112699/1000000)⟩⟩, ⟨.polynomial 20, [44, 73, 8], ⟨56, false, (632271/1000000)⟩⟩, ⟨.polynomial 58, [74, 44, 8], ⟨69, false, (128863/200000)⟩⟩]
def state17 : List Endpoint := [⟨69, false, (128863/200000)⟩, ⟨56, false, (632271/1000000)⟩, ⟨479, true, (112699/1000000)⟩, ⟨567, true, (21907/200000)⟩, ⟨46, true, (121549/1000000)⟩, ⟨157, true, (64/625)⟩, ⟨467, true, (96263/1000000)⟩, ⟨789, true, (15031/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [68, 66, 6], ⟨347, true, (282263/1000000)⟩⟩, ⟨.polynomial 56, [59, 7, 56], ⟨146, true, (282263/1000000)⟩⟩, ⟨.polynomial 30, [23], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [50, 60, 78, 7, 88, 24, 76], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 7, 33, 83, 80, 60, 21], ⟨179, true, (124873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [51, 36, 27, 84, 19, 79], ⟨79, true, (15131/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [52, 37, 28, 85, 56, 47, 73], ⟨347, false, (76779/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 38, 29, 86, 55, 45], ⟨378, false, (477331/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, false, (477331/1000000)⟩, ⟨347, false, (76779/125000)⟩, ⟨79, true, (15131/125000)⟩, ⟨179, true, (124873/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨146, true, (282263/1000000)⟩, ⟨347, true, (282263/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 59, 2, 37, 33, 38, 67], ⟨457, true, (132903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 60, 3, 38, 87, 19, 22], ⟨578, true, (229821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [34, 62, 85, 39, 35, 1, 70], ⟨456, true, (13649/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [35, 63, 86, 40, 85, 18], ⟨689, true, (139561/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [55, 69, 83, 84, 38, 92, 34], ⟨67, true, (125539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 19, 79, 81, 98, 97, 39], ⟨26, true, (53517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 20, 80, 82, 83, 22], ⟨136, true, (62131/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 67, 80, 81, 27, 92, 38], ⟨16, true, (156103/1000000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (156103/1000000)⟩, ⟨136, true, (62131/500000)⟩, ⟨26, true, (53517/500000)⟩, ⟨67, true, (125539/1000000)⟩, ⟨689, true, (139561/1000000)⟩, ⟨456, true, (13649/100000)⟩, ⟨578, true, (229821/1000000)⟩, ⟨457, true, (132903/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 68, 81, 82, 36, 18, 31], ⟨469, true, (32281/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [52, 72, 23, 75, 101, 100, 3], ⟨27, true, (53091/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [52, 69, 13, 73, 36, 75, 33], ⟨478, true, (136697/1000000)⟩⟩, ⟨.polynomial 32, [99, 98, 10], ⟨45, true, (318903/1000000)⟩⟩, ⟨.polynomial 33, [66, 99, 10], ⟨78, false, (276837/500000)⟩⟩, ⟨.polynomial 34, [5, 96, 75], ⟨18, true, (342103/1000000)⟩⟩, ⟨.polynomial 35, [9, 97, 74], ⟨78, true, (311539/1000000)⟩⟩, ⟨.polynomial 36, [19, 95, 91], ⟨234, true, (7629/25000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (7629/25000)⟩, ⟨78, true, (311539/1000000)⟩, ⟨18, true, (342103/1000000)⟩, ⟨78, false, (276837/500000)⟩, ⟨45, true, (318903/1000000)⟩, ⟨478, true, (136697/1000000)⟩, ⟨27, true, (53091/500000)⟩, ⟨469, true, (32281/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨234, true, (7629/25000)⟩, ⟨78, true, (311539/1000000)⟩, ⟨18, true, (342103/1000000)⟩, ⟨78, false, (276837/500000)⟩, ⟨45, true, (318903/1000000)⟩, ⟨478, true, (136697/1000000)⟩, ⟨27, true, (53091/500000)⟩, ⟨469, true, (32281/200000)⟩, ⟨136, true, (62131/500000)⟩, ⟨26, true, (53517/500000)⟩, ⟨67, true, (125539/1000000)⟩, ⟨689, true, (139561/1000000)⟩, ⟨456, true, (13649/100000)⟩, ⟨578, true, (229821/1000000)⟩, ⟨179, true, (124873/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨146, true, (282263/1000000)⟩, ⟨347, true, (282263/1000000)⟩, ⟨157, true, (64/625)⟩, ⟨789, true, (15031/100000)⟩, ⟨137, true, (126711/1000000)⟩, ⟨149, true, (24321/200000)⟩, ⟨59, true, (133731/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 19, 21, 22, 23, 29, 31, 32, 35, 38, 52, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [29, 57, 8], ⟨146, false, (659233/1000000)⟩⟩, ⟨.polynomial 37, [58, 54, 8], ⟨349, true, (69481/200000)⟩⟩, ⟨.polynomial 38, [10, 56, 45], ⟨138, true, (155131/500000)⟩⟩, ⟨.polynomial 39, [23, 54, 17], ⟨139, true, (43073/125000)⟩⟩, ⟨.polynomial 40, [58, 57, 15], ⟨389, true, (325561/1000000)⟩⟩, ⟨.polynomial 41, [52, 10, 47], ⟨148, true, (322697/1000000)⟩⟩, ⟨.polynomial 42, [24, 19, 48], ⟨158, true, (425221/1000000)⟩⟩, ⟨.polynomial 43, [51, 21, 47], ⟨169, true, (310873/1000000)⟩⟩]
def state21 : List Endpoint := [⟨169, true, (310873/1000000)⟩, ⟨158, true, (425221/1000000)⟩, ⟨148, true, (322697/1000000)⟩, ⟨389, true, (325561/1000000)⟩, ⟨139, true, (43073/125000)⟩, ⟨138, true, (155131/500000)⟩, ⟨349, true, (69481/200000)⟩, ⟨146, false, (659233/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [50, 22, 27], ⟨189, true, (368183/1000000)⟩⟩, ⟨.polynomial 45, [75, 73, 31, 11, 43], ⟨15, true, (15729/125000)⟩⟩, ⟨.polynomial 46, [59, 31, 58, 4, 35], ⟨489, true, (16879/125000)⟩⟩, ⟨.polynomial 47, [15, 56, 1, 59, 36], ⟨59, true, (33791/250000)⟩⟩, ⟨.polynomial 48, [61, 57, 60, 5, 37], ⟨589, true, (78749/500000)⟩⟩, ⟨.polynomial 49, [84, 71, 82, 28, 46], ⟨13, true, (170661/1000000)⟩⟩, ⟨.polynomial 5, [72, 59, 10, 64, 42], ⟨149, true, (122191/1000000)⟩⟩, ⟨.polynomial 50, [81, 56, 78, 28, 18], ⟨568, true, (155173/1000000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (155173/1000000)⟩, ⟨149, true, (122191/1000000)⟩, ⟨13, true, (170661/1000000)⟩, ⟨589, true, (78749/500000)⟩, ⟨59, true, (33791/250000)⟩, ⟨489, true, (16879/125000)⟩, ⟨15, true, (15729/125000)⟩, ⟨189, true, (368183/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [79, 35, 78, 57, 19], ⟨689, true, (141817/1000000)⟩⟩, ⟨.polynomial 51, [34, 5, 68, 21, 15, 84, 55], ⟨479, true, (57113/500000)⟩⟩, ⟨.polynomial 52, [60, 88, 70, 8, 15, 85, 53], ⟨137, true, (127449/1000000)⟩⟩, ⟨.polynomial 10, [71, 7, 14, 86, 70, 85, 57], ⟨789, true, (37801/250000)⟩⟩, ⟨.polynomial 53, [36, 71, 64, 18, 67, 73, 46], ⟨467, true, (97403/1000000)⟩⟩, ⟨.polynomial 54, [23, 44, 12, 88, 85, 34, 55], ⟨157, true, (51977/500000)⟩⟩, ⟨.polynomial 14, [94, 6, 82, 88, 31, 71, 53], ⟨46, true, (122379/1000000)⟩⟩, ⟨.polynomial 16, [89, 63, 10, 33, 11, 64, 57], ⟨567, true, (13817/125000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (13817/125000)⟩, ⟨46, true, (122379/1000000)⟩, ⟨157, true, (51977/500000)⟩, ⟨467, true, (97403/1000000)⟩, ⟨789, true, (37801/250000)⟩, ⟨137, true, (127449/1000000)⟩, ⟨479, true, (57113/500000)⟩, ⟨689, true, (141817/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [59, 87, 8], ⟨56, false, (314161/500000)⟩⟩, ⟨.polynomial 58, [88, 59, 8], ⟨69, false, (320839/500000)⟩⟩, ⟨.polynomial 55, [83, 81, 5], ⟨347, true, (283403/1000000)⟩⟩, ⟨.polynomial 56, [74, 6, 71], ⟨146, true, (283403/1000000)⟩⟩, ⟨.polynomial 30, [28], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [65, 75, 92, 6, 102, 29, 90], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 40, 97, 94, 75, 22], ⟨179, true, (1957/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [66, 44, 32, 98, 19, 93], ⟨79, true, (60839/500000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (60839/500000)⟩, ⟨179, true, (1957/15625)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨146, true, (283403/1000000)⟩, ⟨347, true, (283403/1000000)⟩, ⟨69, false, (320839/500000)⟩, ⟨56, false, (314161/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [67, 45, 33, 99, 71, 62, 88], ⟨347, false, (61391/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [68, 46, 34, 100, 70, 60], ⟨378, false, (23863/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 74, 2, 44, 38, 46, 82], ⟨457, true, (133987/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 75, 3, 45, 101, 19, 22], ⟨578, true, (233721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 77, 99, 46, 40, 1, 85], ⟨456, true, (137829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [40, 78, 100, 47, 99, 17], ⟨689, true, (141967/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [70, 84, 97, 98, 44, 106, 39], ⟨67, true, (31413/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 18, 94, 96, 112, 111, 45], ⟨26, true, (107043/1000000)⟩⟩]
def state25 : List Endpoint := [⟨26, true, (107043/1000000)⟩, ⟨67, true, (31413/250000)⟩, ⟨689, true, (141967/1000000)⟩, ⟨456, true, (137829/1000000)⟩, ⟨578, true, (233721/1000000)⟩, ⟨457, true, (133987/1000000)⟩, ⟨378, false, (23863/50000)⟩, ⟨347, false, (61391/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨26, true, (107043/1000000)⟩, ⟨67, true, (31413/250000)⟩, ⟨689, true, (141967/1000000)⟩, ⟨456, true, (137829/1000000)⟩, ⟨578, true, (233721/1000000)⟩, ⟨457, true, (133987/1000000)⟩, ⟨378, false, (23863/50000)⟩, ⟨347, false, (61391/100000)⟩, ⟨179, true, (1957/15625)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨146, true, (283403/1000000)⟩, ⟨347, true, (283403/1000000)⟩, ⟨157, true, (51977/500000)⟩, ⟨467, true, (97403/1000000)⟩, ⟨789, true, (37801/250000)⟩, ⟨137, true, (127449/1000000)⟩, ⟨479, true, (57113/500000)⟩, ⟨149, true, (122191/1000000)⟩, ⟨13, true, (170661/1000000)⟩, ⟨59, true, (33791/250000)⟩, ⟨489, true, (16879/125000)⟩, ⟨148, true, (322697/1000000)⟩, ⟨349, true, (69481/200000)⟩, ⟨146, false, (659233/1000000)⟩, ⟨18, true, (342103/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 25, 26, 28, 29, 34, 38, 39, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 14, 58, 60, 61, 16], ⟨136, true, (124439/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 45, 58, 59, 20, 69, 26], ⟨16, true, (156673/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 46, 59, 60, 25, 19, 23], ⟨469, true, (81859/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 50, 17, 53, 78, 77, 3], ⟨27, true, (106199/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [31, 47, 12, 51, 26, 53, 25], ⟨478, true, (27419/200000)⟩⟩, ⟨.polynomial 32, [76, 75, 10], ⟨45, true, (319987/1000000)⟩⟩, ⟨.polynomial 33, [44, 76, 10], ⟨78, false, (274887/500000)⟩⟩, ⟨.polynomial 34, [5, 73, 53], ⟨18, true, (342673/1000000)⟩⟩]
def state26 : List Endpoint := [⟨18, true, (342673/1000000)⟩, ⟨78, false, (274887/500000)⟩, ⟨45, true, (319987/1000000)⟩, ⟨478, true, (27419/200000)⟩, ⟨27, true, (106199/1000000)⟩, ⟨469, true, (81859/500000)⟩, ⟨16, true, (156673/1000000)⟩, ⟨136, true, (124439/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [9, 74, 52], ⟨78, true, (77913/250000)⟩⟩, ⟨.polynomial 36, [18, 72, 69], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 59, [42, 70, 9], ⟨146, false, (41191/62500)⟩⟩, ⟨.polynomial 37, [71, 67, 8], ⟨349, true, (174859/500000)⟩⟩, ⟨.polynomial 38, [11, 69, 58], ⟨138, true, (310439/1000000)⟩⟩, ⟨.polynomial 39, [29, 67, 21], ⟨139, true, (345697/1000000)⟩⟩, ⟨.polynomial 40, [71, 70, 16], ⟨389, true, (327967/1000000)⟩⟩, ⟨.polynomial 41, [65, 10, 60], ⟨148, true, (64619/200000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (64619/200000)⟩, ⟨389, true, (327967/1000000)⟩, ⟨139, true, (345697/1000000)⟩, ⟨138, true, (310439/1000000)⟩, ⟨349, true, (174859/500000)⟩, ⟨146, false, (41191/62500)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (77913/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [29, 20, 61], ⟨158, true, (17227/40000)⟩⟩, ⟨.polynomial 43, [64, 25, 60], ⟨169, true, (19453/62500)⟩⟩, ⟨.polynomial 44, [63, 26, 33], ⟨189, true, (92363/250000)⟩⟩, ⟨.polynomial 45, [88, 86, 39, 11, 56], ⟨15, true, (1581/12500)⟩⟩, ⟨.polynomial 46, [72, 38, 71, 4, 48], ⟨489, true, (33833/250000)⟩⟩, ⟨.polynomial 47, [15, 69, 1, 72, 49], ⟨59, true, (13569/100000)⟩⟩, ⟨.polynomial 48, [74, 70, 73, 5, 50], ⟨589, true, (39789/250000)⟩⟩, ⟨.polynomial 49, [97, 84, 95, 33, 59], ⟨13, true, (170773/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (170773/1000000)⟩, ⟨589, true, (39789/250000)⟩, ⟨59, true, (13569/100000)⟩, ⟨489, true, (33833/250000)⟩, ⟨15, true, (1581/12500)⟩, ⟨189, true, (92363/250000)⟩, ⟨169, true, (19453/62500)⟩, ⟨158, true, (17227/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 5, [85, 72, 10, 77, 55], ⟨149, true, (30587/250000)⟩⟩, ⟨.polynomial 50, [94, 69, 91, 29, 18], ⟨568, true, (156933/1000000)⟩⟩, ⟨.polynomial 57, [92, 41, 91, 70, 19], ⟨689, true, (5719/40000)⟩⟩, ⟨.polynomial 51, [39, 5, 81, 21, 15, 97, 68], ⟨479, true, (28733/250000)⟩⟩, ⟨.polynomial 52, [73, 101, 83, 8, 15, 98, 66], ⟨137, true, (63837/500000)⟩⟩, ⟨.polynomial 10, [84, 7, 14, 99, 83, 98, 70], ⟨789, true, (151627/1000000)⟩⟩, ⟨.polynomial 53, [41, 84, 77, 18, 80, 86, 59], ⟨467, true, (24467/250000)⟩⟩, ⟨.polynomial 54, [23, 57, 12, 101, 98, 35, 68], ⟨157, true, (104569/1000000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (104569/1000000)⟩, ⟨467, true, (24467/250000)⟩, ⟨789, true, (151627/1000000)⟩, ⟨137, true, (63837/500000)⟩, ⟨479, true, (28733/250000)⟩, ⟨689, true, (5719/40000)⟩, ⟨568, true, (156933/1000000)⟩, ⟨149, true, (30587/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨157, true, (104569/1000000)⟩, ⟨467, true, (24467/250000)⟩, ⟨789, true, (151627/1000000)⟩, ⟨137, true, (63837/500000)⟩, ⟨479, true, (28733/250000)⟩, ⟨689, true, (5719/40000)⟩, ⟨568, true, (156933/1000000)⟩, ⟨149, true, (30587/250000)⟩, ⟨13, true, (170773/1000000)⟩, ⟨589, true, (39789/250000)⟩, ⟨59, true, (13569/100000)⟩, ⟨489, true, (33833/250000)⟩, ⟨169, true, (19453/62500)⟩, ⟨148, true, (64619/200000)⟩, ⟨349, true, (174859/500000)⟩, ⟨146, false, (41191/62500)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (77913/250000)⟩, ⟨18, true, (342673/1000000)⟩, ⟨78, false, (274887/500000)⟩, ⟨45, true, (319987/1000000)⟩, ⟨27, true, (106199/1000000)⟩, ⟨26, true, (107043/1000000)⟩, ⟨67, true, (31413/250000)⟩, ⟨456, true, (137829/1000000)⟩, ⟨578, true, (233721/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 20, 21, 22, 23, 24, 25, 26, 28, 32, 33, 35, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 14, [75, 6, 63, 69, 22, 52, 34], ⟨46, true, (122747/1000000)⟩⟩, ⟨.polynomial 16, [70, 44, 10, 24, 11, 45, 38], ⟨567, true, (2217/20000)⟩⟩, ⟨.polynomial 20, [40, 68, 8], ⟨56, false, (313281/500000)⟩⟩, ⟨.polynomial 58, [69, 40, 8], ⟨69, false, (16013/25000)⟩⟩, ⟨.polynomial 55, [64, 62, 5], ⟨347, true, (70967/250000)⟩⟩, ⟨.polynomial 56, [55, 6, 52], ⟨146, true, (70967/250000)⟩⟩, ⟨.polynomial 30, [22], ⟨123, true, (305203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 56, 73, 6, 83, 23, 71], ⟨236, true, (14901/125000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (14901/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨146, true, (70967/250000)⟩, ⟨347, true, (70967/250000)⟩, ⟨69, false, (16013/25000)⟩, ⟨56, false, (313281/500000)⟩, ⟨567, true, (2217/20000)⟩, ⟨46, true, (122747/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 31, 78, 75, 56, 20], ⟨179, true, (62697/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [47, 34, 26, 79, 19, 74], ⟨79, true, (121883/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [48, 35, 27, 80, 52, 43, 69], ⟨347, false, (76733/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 36, 28, 81, 51, 41], ⟨378, false, (1909/4000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 55, 2, 35, 32, 36, 63], ⟨457, true, (134487/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 56, 3, 36, 82, 19, 22], ⟨578, true, (58837/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 58, 80, 37, 34, 1, 66], ⟨456, true, (27683/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [34, 59, 81, 38, 80, 17], ⟨689, true, (71523/500000)⟩⟩]
def state31 : List Endpoint := [⟨689, true, (71523/500000)⟩, ⟨456, true, (27683/200000)⟩, ⟨578, true, (58837/250000)⟩, ⟨457, true, (134487/1000000)⟩, ⟨378, false, (1909/4000)⟩, ⟨347, false, (76733/125000)⟩, ⟨79, true, (121883/1000000)⟩, ⟨179, true, (62697/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 65, 78, 79, 37, 87, 33], ⟨67, true, (12567/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 18, 75, 77, 93, 92, 38], ⟨26, true, (53523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 19, 76, 78, 79, 21], ⟨136, true, (124483/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 63, 76, 77, 27, 87, 37], ⟨16, true, (19601/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 64, 77, 78, 34, 24, 31], ⟨469, true, (164659/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [36, 68, 22, 71, 96, 95, 3], ⟨27, true, (106203/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [49, 65, 13, 69, 35, 71, 33], ⟨478, true, (137209/1000000)⟩⟩, ⟨.polynomial 32, [94, 93, 10], ⟨45, true, (320487/1000000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (320487/1000000)⟩, ⟨478, true, (137209/1000000)⟩, ⟨27, true, (106203/1000000)⟩, ⟨469, true, (164659/1000000)⟩, ⟨16, true, (19601/125000)⟩, ⟨136, true, (124483/1000000)⟩, ⟨26, true, (53523/500000)⟩, ⟨67, true, (12567/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [62, 94, 10], ⟨78, false, (548147/1000000)⟩⟩, ⟨.polynomial 34, [5, 91, 71], ⟨18, true, (42851/125000)⟩⟩, ⟨.polynomial 35, [9, 92, 70], ⟨78, true, (31167/100000)⟩⟩, ⟨.polynomial 36, [19, 90, 87], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 59, [60, 88, 9], ⟨146, false, (164753/250000)⟩⟩, ⟨.polynomial 37, [89, 85, 8], ⟨349, true, (350659/1000000)⟩⟩, ⟨.polynomial 38, [11, 87, 76], ⟨138, true, (310483/1000000)⟩⟩, ⟨.polynomial 39, [34, 85, 22], ⟨139, true, (86517/250000)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (86517/250000)⟩, ⟨138, true, (310483/1000000)⟩, ⟨349, true, (350659/1000000)⟩, ⟨146, false, (164753/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (31167/100000)⟩, ⟨18, true, (42851/125000)⟩, ⟨78, false, (548147/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨139, true, (86517/250000)⟩, ⟨138, true, (310483/1000000)⟩, ⟨349, true, (350659/1000000)⟩, ⟨146, false, (164753/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (31167/100000)⟩, ⟨18, true, (42851/125000)⟩, ⟨78, false, (548147/1000000)⟩, ⟨45, true, (320487/1000000)⟩, ⟨478, true, (137209/1000000)⟩, ⟨27, true, (106203/1000000)⟩, ⟨26, true, (53523/500000)⟩, ⟨67, true, (12567/100000)⟩, ⟨689, true, (71523/500000)⟩, ⟨456, true, (27683/200000)⟩, ⟨578, true, (58837/250000)⟩, ⟨179, true, (62697/500000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨146, true, (70967/250000)⟩, ⟨347, true, (70967/250000)⟩, ⟨157, true, (104569/1000000)⟩, ⟨789, true, (151627/1000000)⟩, ⟨149, true, (30587/250000)⟩, ⟨59, true, (13569/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 23, 25, 26, 27, 32, 34, 39, 42, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [54, 53, 13], ⟨389, true, (164523/500000)⟩⟩, ⟨.polynomial 41, [48, 10, 43], ⟨148, true, (323209/1000000)⟩⟩, ⟨.polynomial 42, [22, 17, 44], ⟨158, true, (432917/1000000)⟩⟩, ⟨.polynomial 43, [47, 19, 43], ⟨169, true, (155697/500000)⟩⟩, ⟨.polynomial 44, [46, 20, 25], ⟨189, true, (370021/1000000)⟩⟩, ⟨.polynomial 45, [71, 69, 28, 11, 39], ⟨15, true, (63353/500000)⟩⟩, ⟨.polynomial 46, [55, 28, 54, 4, 32], ⟨489, true, (67707/500000)⟩⟩, ⟨.polynomial 47, [15, 52, 1, 55, 33], ⟨59, true, (135911/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (135911/1000000)⟩, ⟨489, true, (67707/500000)⟩, ⟨15, true, (63353/500000)⟩, ⟨189, true, (370021/1000000)⟩, ⟨169, true, (155697/500000)⟩, ⟨158, true, (432917/1000000)⟩, ⟨148, true, (323209/1000000)⟩, ⟨389, true, (164523/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [57, 53, 56, 5, 34], ⟨589, true, (159837/1000000)⟩⟩, ⟨.polynomial 49, [80, 67, 78, 26, 42], ⟨13, true, (85393/500000)⟩⟩, ⟨.polynomial 5, [68, 55, 10, 60, 39], ⟨149, true, (153/1250)⟩⟩, ⟨.polynomial 50, [77, 52, 74, 26, 18], ⟨568, true, (6307/40000)⟩⟩, ⟨.polynomial 57, [75, 33, 74, 53, 19], ⟨689, true, (143471/1000000)⟩⟩, ⟨.polynomial 51, [32, 5, 64, 21, 15, 80, 51], ⟨479, true, (28807/250000)⟩⟩, ⟨.polynomial 52, [56, 84, 66, 8, 15, 81, 49], ⟨137, true, (127751/1000000)⟩⟩, ⟨.polynomial 10, [67, 7, 14, 82, 66, 81, 53], ⟨789, true, (37953/250000)⟩⟩]
def state35 : List Endpoint := [⟨789, true, (37953/250000)⟩, ⟨137, true, (127751/1000000)⟩, ⟨479, true, (28807/250000)⟩, ⟨689, true, (143471/1000000)⟩, ⟨568, true, (6307/40000)⟩, ⟨149, true, (153/1250)⟩, ⟨13, true, (85393/500000)⟩, ⟨589, true, (159837/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [34, 67, 60, 18, 63, 69, 43], ⟨467, true, (98057/1000000)⟩⟩, ⟨.polynomial 54, [23, 41, 12, 84, 81, 32, 51], ⟨157, true, (52409/500000)⟩⟩, ⟨.polynomial 14, [90, 6, 78, 84, 29, 67, 49], ⟨46, true, (61451/500000)⟩⟩, ⟨.polynomial 16, [85, 59, 10, 31, 11, 60, 53], ⟨567, true, (55487/500000)⟩⟩, ⟨.polynomial 20, [55, 83, 8], ⟨56, false, (31291/50000)⟩⟩, ⟨.polynomial 58, [84, 55, 8], ⟨69, false, (80003/125000)⟩⟩, ⟨.polynomial 55, [79, 77, 5], ⟨347, true, (284057/1000000)⟩⟩, ⟨.polynomial 56, [70, 6, 67], ⟨146, true, (284057/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (284057/1000000)⟩, ⟨347, true, (284057/1000000)⟩, ⟨69, false, (80003/125000)⟩, ⟨56, false, (31291/50000)⟩, ⟨567, true, (55487/500000)⟩, ⟨46, true, (61451/500000)⟩, ⟨157, true, (52409/500000)⟩, ⟨467, true, (98057/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [28], ⟨123, true, (38151/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [61, 71, 88, 6, 98, 29, 86], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 38, 93, 90, 71, 22], ⟨179, true, (62727/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [62, 42, 32, 94, 19, 89], ⟨79, true, (30491/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [63, 43, 33, 95, 67, 58, 84], ⟨347, false, (613857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 44, 34, 96, 66, 57], ⟨378, false, (7457/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 70, 2, 42, 38, 44, 78], ⟨457, true, (134709/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 71, 3, 43, 97, 19, 22], ⟨578, true, (236031/1000000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (236031/1000000)⟩, ⟨457, true, (134709/1000000)⟩, ⟨378, false, (7457/15625)⟩, ⟨347, false, (613857/1000000)⟩, ⟨79, true, (30491/250000)⟩, ⟨179, true, (62727/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨123, true, (38151/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨578, true, (236031/1000000)⟩, ⟨457, true, (134709/1000000)⟩, ⟨378, false, (7457/15625)⟩, ⟨347, false, (613857/1000000)⟩, ⟨179, true, (62727/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨146, true, (284057/1000000)⟩, ⟨347, true, (284057/1000000)⟩, ⟨157, true, (52409/500000)⟩, ⟨467, true, (98057/1000000)⟩, ⟨789, true, (37953/250000)⟩, ⟨137, true, (127751/1000000)⟩, ⟨479, true, (28807/250000)⟩, ⟨149, true, (153/1250)⟩, ⟨13, true, (85393/500000)⟩, ⟨59, true, (135911/1000000)⟩, ⟨489, true, (67707/500000)⟩, ⟨148, true, (323209/1000000)⟩, ⟨349, true, (350659/1000000)⟩, ⟨146, false, (164753/250000)⟩, ⟨78, true, (31167/100000)⟩, ⟨18, true, (42851/125000)⟩, ⟨78, false, (548147/1000000)⟩, ⟨45, true, (320487/1000000)⟩, ⟨27, true, (106203/1000000)⟩, ⟨67, true, (12567/100000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 21, 22, 24, 25, 30, 34, 35, 37, 38, 39, 40, 42, 44, 56, 57, 58, 59, 61, 64, 65, 66, 67, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 38, 58, 26, 24, 1, 46], ⟨456, true, (8667/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [24, 39, 59, 27, 58, 12], ⟨689, true, (71751/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [34, 45, 57, 58, 27, 65, 23], ⟨67, true, (125673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 13, 55, 56, 71, 70, 28], ⟨26, true, (107047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 14, 56, 57, 58, 16], ⟨136, true, (7781/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 43, 56, 57, 20, 65, 27], ⟨16, true, (156837/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 44, 57, 58, 25, 19, 23], ⟨469, true, (165039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 48, 17, 51, 74, 73, 3], ⟨27, true, (26551/250000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (26551/250000)⟩, ⟨469, true, (165039/1000000)⟩, ⟨16, true, (156837/1000000)⟩, ⟨136, true, (7781/62500)⟩, ⟨26, true, (107047/1000000)⟩, ⟨67, true, (125673/1000000)⟩, ⟨689, true, (71751/500000)⟩, ⟨456, true, (8667/62500)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [36, 45, 12, 49, 26, 51, 25], ⟨478, true, (3431/25000)⟩⟩, ⟨.polynomial 32, [72, 71, 10], ⟨45, true, (320709/1000000)⟩⟩, ⟨.polynomial 33, [45, 72, 10], ⟨78, false, (68433/125000)⟩⟩, ⟨.polynomial 34, [5, 69, 51], ⟨18, true, (342837/1000000)⟩⟩, ⟨.polynomial 35, [9, 70, 50], ⟨78, true, (311673/1000000)⟩⟩, ⟨.polynomial 36, [18, 69, 66], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 37, [67, 64, 7], ⟨349, true, (351039/1000000)⟩⟩, ⟨.polynomial 38, [10, 66, 55], ⟨138, true, (9703/31250)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (9703/31250)⟩, ⟨349, true, (351039/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (311673/1000000)⟩, ⟨18, true, (342837/1000000)⟩, ⟨78, false, (68433/125000)⟩, ⟨45, true, (320709/1000000)⟩, ⟨478, true, (3431/25000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 39, [28, 64, 20], ⟨139, true, (69241/200000)⟩⟩, ⟨.polynomial 40, [68, 67, 15], ⟨389, true, (164751/500000)⟩⟩, ⟨.polynomial 41, [62, 9, 57], ⟨148, true, (8081/25000)⟩⟩, ⟨.polynomial 42, [28, 19, 58], ⟨158, true, (433849/1000000)⟩⟩, ⟨.polynomial 43, [61, 24, 57], ⟨169, true, (155727/500000)⟩⟩, ⟨.polynomial 44, [60, 25, 32], ⟨189, true, (185133/500000)⟩⟩, ⟨.polynomial 45, [83, 81, 38, 10, 56], ⟨15, true, (126797/1000000)⟩⟩, ⟨.polynomial 1, [85, 80, 39, 10, 58], ⟨79, true, (24393/200000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (24393/200000)⟩, ⟨15, true, (126797/1000000)⟩, ⟨189, true, (185133/500000)⟩, ⟨169, true, (155727/500000)⟩, ⟨158, true, (433849/1000000)⟩, ⟨148, true, (8081/25000)⟩, ⟨389, true, (164751/500000)⟩, ⟨139, true, (69241/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [70, 38, 69, 5, 53], ⟨489, true, (135439/1000000)⟩⟩, ⟨.polynomial 47, [15, 67, 2, 70, 54], ⟨59, true, (68003/500000)⟩⟩, ⟨.polynomial 48, [72, 68, 71, 6, 55], ⟨589, true, (4003/25000)⟩⟩, ⟨.polynomial 49, [93, 81, 91, 33, 60], ⟨13, true, (42697/250000)⟩⟩, ⟨.polynomial 5, [82, 70, 11, 75, 59], ⟨149, true, (122419/1000000)⟩⟩, ⟨.polynomial 50, [90, 67, 87, 29, 18], ⟨568, true, (39497/250000)⟩⟩, ⟨.polynomial 57, [88, 41, 87, 68, 19], ⟨689, true, (143681/1000000)⟩⟩, ⟨.polynomial 51, [39, 5, 79, 21, 16, 93, 67], ⟨479, true, (14419/125000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (14419/125000)⟩, ⟨689, true, (143681/1000000)⟩, ⟨568, true, (39497/250000)⟩, ⟨149, true, (122419/1000000)⟩, ⟨13, true, (42697/250000)⟩, ⟨589, true, (4003/25000)⟩, ⟨59, true, (68003/500000)⟩, ⟨489, true, (135439/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨479, true, (14419/125000)⟩, ⟨689, true, (143681/1000000)⟩, ⟨568, true, (39497/250000)⟩, ⟨149, true, (122419/1000000)⟩, ⟨13, true, (42697/250000)⟩, ⟨589, true, (4003/25000)⟩, ⟨59, true, (68003/500000)⟩, ⟨489, true, (135439/1000000)⟩, ⟨79, true, (24393/200000)⟩, ⟨15, true, (126797/1000000)⟩, ⟨189, true, (185133/500000)⟩, ⟨169, true, (155727/500000)⟩, ⟨148, true, (8081/25000)⟩, ⟨389, true, (164751/500000)⟩, ⟨138, true, (9703/31250)⟩, ⟨349, true, (351039/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (311673/1000000)⟩, ⟨18, true, (342837/1000000)⟩, ⟨78, false, (68433/125000)⟩, ⟨45, true, (320709/1000000)⟩, ⟨27, true, (26551/250000)⟩, ⟨67, true, (125673/1000000)⟩, ⟨456, true, (8667/62500)⟩, ⟨578, true, (236031/1000000)⟩, ⟨378, false, (7457/15625)⟩, ⟨236, true, (119209/1000000)⟩, ⟨146, true, (284057/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 29, 31, 32, 34, 37, 39, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [39, 64, 49, 9, 14, 62, 35], ⟨137, true, (127781/1000000)⟩⟩, ⟨.polynomial 10, [50, 7, 14, 63, 49, 62, 37], ⟨789, true, (15189/100000)⟩⟩, ⟨.polynomial 53, [29, 50, 43, 17, 46, 52, 33], ⟨467, true, (49067/500000)⟩⟩, ⟨.polynomial 54, [21, 31, 13, 65, 62, 27, 37], ⟨157, true, (2623/25000)⟩⟩, ⟨.polynomial 16, [65, 41, 9, 26, 10, 42, 38], ⟨567, true, (4441/40000)⟩⟩, ⟨.polynomial 20, [40, 63, 7], ⟨56, false, (625507/1000000)⟩⟩, ⟨.polynomial 60, [28, 14, 43], ⟨69, true, (170319/500000)⟩⟩, ⟨.polynomial 58, [65, 41, 8], ⟨69, false, (319907/500000)⟩⟩]
def state42 : List Endpoint := [⟨69, false, (319907/500000)⟩, ⟨69, true, (170319/500000)⟩, ⟨56, false, (625507/1000000)⟩, ⟨567, true, (4441/40000)⟩, ⟨157, true, (2623/25000)⟩, ⟨467, true, (49067/500000)⟩, ⟨789, true, (15189/100000)⟩, ⟨137, true, (127781/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [61, 60, 5], ⟨347, true, (142067/500000)⟩⟩, ⟨.polynomial 56, [53, 6, 50], ⟨146, true, (142067/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 5, 32, 72, 69, 52, 21], ⟨179, true, (125479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [46, 35, 28, 73, 17, 68], ⟨79, true, (121999/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 49, 0, 34, 32, 35, 57], ⟨457, true, (134807/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 50, 1, 35, 74, 15, 18], ⟨578, true, (118159/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 52, 72, 36, 34, 1, 60], ⟨456, true, (138783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [34, 53, 73, 37, 72, 13], ⟨689, true, (71847/500000)⟩⟩]
def state43 : List Endpoint := [⟨689, true, (71847/500000)⟩, ⟨456, true, (138783/1000000)⟩, ⟨578, true, (118159/500000)⟩, ⟨457, true, (134807/1000000)⟩, ⟨79, true, (121999/1000000)⟩, ⟨179, true, (125479/1000000)⟩, ⟨146, true, (142067/500000)⟩, ⟨347, true, (142067/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [50, 0, 9, 74, 51, 22], ⟨56, false, (62537/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 60, 72, 73, 38, 80, 34], ⟨67, true, (62837/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [43, 56, 69, 70, 22, 78, 36], ⟨16, true, (156843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [44, 57, 70, 71, 34, 19, 26], ⟨469, true, (165193/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [49, 57, 9, 61, 32, 63, 27], ⟨478, true, (137249/1000000)⟩⟩, ⟨.polynomial 32, [84, 83, 8], ⟨45, true, (320807/1000000)⟩⟩, ⟨.polynomial 33, [57, 84, 8], ⟨78, false, (547177/1000000)⟩⟩, ⟨.polynomial 34, [4, 81, 63], ⟨18, true, (342843/1000000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (342843/1000000)⟩, ⟨78, false, (547177/1000000)⟩, ⟨45, true, (320807/1000000)⟩, ⟨478, true, (137249/1000000)⟩, ⟨469, true, (165193/1000000)⟩, ⟨16, true, (156843/1000000)⟩, ⟨67, true, (62837/500000)⟩, ⟨56, false, (62537/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨18, true, (342843/1000000)⟩, ⟨78, false, (547177/1000000)⟩, ⟨45, true, (320807/1000000)⟩, ⟨478, true, (137249/1000000)⟩, ⟨469, true, (165193/1000000)⟩, ⟨67, true, (62837/500000)⟩, ⟨56, false, (62537/100000)⟩, ⟨689, true, (71847/500000)⟩, ⟨456, true, (138783/1000000)⟩, ⟨578, true, (118159/500000)⟩, ⟨179, true, (125479/1000000)⟩, ⟨146, true, (142067/500000)⟩, ⟨347, true, (142067/500000)⟩, ⟨157, true, (2623/25000)⟩, ⟨789, true, (15189/100000)⟩, ⟨137, true, (127781/1000000)⟩, ⟨149, true, (122419/1000000)⟩, ⟨13, true, (42697/250000)⟩, ⟨59, true, (68003/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨378, false, (7457/15625)⟩, ⟨236, true, (119209/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15, 20, 22, 23, 27, 28, 30, 40, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [5, 50, 31], ⟨78, true, (155837/500000)⟩⟩, ⟨.polynomial 37, [47, 44, 5], ⟨349, true, (351193/1000000)⟩⟩, ⟨.polynomial 39, [17, 43, 12], ⟨139, true, (17313/50000)⟩⟩, ⟨.polynomial 40, [47, 46, 10], ⟨389, true, (164847/500000)⟩⟩, ⟨.polynomial 41, [41, 7, 36], ⟨148, true, (323249/1000000)⟩⟩, ⟨.polynomial 42, [18, 14, 37], ⟨158, true, (217119/500000)⟩⟩, ⟨.polynomial 43, [40, 16, 36], ⟨169, true, (311479/1000000)⟩⟩, ⟨.polynomial 44, [39, 17, 21], ⟨189, true, (370369/1000000)⟩⟩]
def state45 : List Endpoint := [⟨189, true, (370369/1000000)⟩, ⟨169, true, (311479/1000000)⟩, ⟨158, true, (217119/500000)⟩, ⟨148, true, (323249/1000000)⟩, ⟨389, true, (164847/500000)⟩, ⟨139, true, (17313/50000)⟩, ⟨349, true, (351193/1000000)⟩, ⟨78, true, (155837/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [61, 59, 26, 8, 35], ⟨15, true, (25367/200000)⟩⟩, ⟨.polynomial 46, [48, 25, 47, 4, 33], ⟨489, true, (16931/125000)⟩⟩, ⟨.polynomial 47, [12, 45, 1, 48, 34], ⟨59, true, (8503/62500)⟩⟩, ⟨.polynomial 48, [50, 46, 49, 5, 35], ⟨589, true, (160239/1000000)⟩⟩, ⟨.polynomial 5, [59, 47, 9, 52, 38], ⟨149, true, (122427/1000000)⟩⟩, ⟨.polynomial 50, [66, 44, 63, 22, 14], ⟨568, true, (158119/1000000)⟩⟩, ⟨.polynomial 57, [64, 28, 63, 45, 15], ⟨689, true, (14377/100000)⟩⟩, ⟨.polynomial 51, [27, 4, 56, 17, 13, 69, 44], ⟨479, true, (23081/200000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (23081/200000)⟩, ⟨689, true, (14377/100000)⟩, ⟨568, true, (158119/1000000)⟩, ⟨149, true, (122427/1000000)⟩, ⟨589, true, (160239/1000000)⟩, ⟨59, true, (8503/62500)⟩, ⟨489, true, (16931/125000)⟩, ⟨15, true, (25367/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 10, [58, 5, 12, 70, 57, 69, 45], ⟨789, true, (37981/250000)⟩⟩, ⟨.polynomial 53, [28, 58, 51, 15, 54, 60, 42], ⟨467, true, (19633/200000)⟩⟩, ⟨.polynomial 54, [18, 40, 10, 72, 69, 27, 45], ⟨157, true, (52481/500000)⟩⟩, ⟨.polynomial 16, [72, 49, 7, 24, 8, 50, 46], ⟨567, true, (111047/1000000)⟩⟩, ⟨.polynomial 58, [70, 47, 5], ⟨69, false, (25589/40000)⟩⟩, ⟨.polynomial 55, [67, 66, 3], ⟨347, true, (56833/200000)⟩⟩, ⟨.polynomial 56, [59, 4, 56], ⟨146, true, (56833/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [29, 3, 28, 77, 74, 58, 16], ⟨179, true, (12549/100000)⟩⟩]
def state47 : List Endpoint := [⟨179, true, (12549/100000)⟩, ⟨146, true, (56833/200000)⟩, ⟨347, true, (56833/200000)⟩, ⟨69, false, (25589/40000)⟩, ⟨567, true, (111047/1000000)⟩, ⟨157, true, (52481/500000)⟩, ⟨467, true, (19633/200000)⟩, ⟨789, true, (37981/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [52, 33, 23, 78, 13, 73], ⟨79, true, (61007/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 55, 0, 30, 27, 33, 63], ⟨457, true, (134849/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 56, 1, 31, 79, 12, 14], ⟨578, true, (236439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [28, 58, 77, 32, 29, 1, 66], ⟨456, true, (138831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [29, 59, 78, 33, 77, 11], ⟨689, true, (4493/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [49, 60, 73, 74, 46, 81, 29], ⟨16, true, (39211/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [50, 61, 74, 75, 28, 14, 20], ⟨469, true, (82629/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [54, 61, 7, 65, 26, 67, 21], ⟨478, true, (34313/250000)⟩⟩]
def state48 : List Endpoint := [⟨478, true, (34313/250000)⟩, ⟨469, true, (82629/500000)⟩, ⟨16, true, (39211/250000)⟩, ⟨689, true, (4493/31250)⟩, ⟨456, true, (138831/1000000)⟩, ⟨578, true, (236439/1000000)⟩, ⟨457, true, (134849/1000000)⟩, ⟨79, true, (61007/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨478, true, (34313/250000)⟩, ⟨469, true, (82629/500000)⟩, ⟨16, true, (39211/250000)⟩, ⟨689, true, (4493/31250)⟩, ⟨456, true, (138831/1000000)⟩, ⟨578, true, (236439/1000000)⟩, ⟨457, true, (134849/1000000)⟩, ⟨179, true, (12549/100000)⟩, ⟨146, true, (56833/200000)⟩, ⟨347, true, (56833/200000)⟩, ⟨157, true, (52481/500000)⟩, ⟨789, true, (37981/250000)⟩, ⟨149, true, (122427/1000000)⟩, ⟨59, true, (8503/62500)⟩, ⟨78, true, (155837/500000)⟩, ⟨67, true, (62837/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨378, false, (7457/15625)⟩, ⟨236, true, (119209/1000000)⟩, ⟨579, true, (25943/250000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 15, 19, 21, 31, 37, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 32, [46, 45, 6], ⟨45, true, (320849/1000000)⟩⟩, ⟨.polynomial 33, [24, 46, 6], ⟨78, false, (34191/62500)⟩⟩, ⟨.polynomial 34, [4, 44, 30], ⟨18, true, (85711/250000)⟩⟩, ⟨.polynomial 37, [42, 39, 4], ⟨349, true, (175629/500000)⟩⟩, ⟨.polynomial 40, [41, 40, 7], ⟨389, true, (20611/62500)⟩⟩, ⟨.polynomial 41, [36, 5, 32], ⟨148, true, (80813/250000)⟩⟩, ⟨.polynomial 42, [16, 11, 33], ⟨158, true, (434401/1000000)⟩⟩, ⟨.polynomial 44, [34, 14, 18], ⟨189, true, (185207/500000)⟩⟩]
def state49 : List Endpoint := [⟨189, true, (185207/500000)⟩, ⟨158, true, (434401/1000000)⟩, ⟨148, true, (80813/250000)⟩, ⟨389, true, (20611/62500)⟩, ⟨349, true, (175629/500000)⟩, ⟨18, true, (85711/250000)⟩, ⟨78, false, (34191/62500)⟩, ⟨45, true, (320849/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 45, [52, 51, 21, 5, 30], ⟨15, true, (31713/250000)⟩⟩, ⟨.polynomial 46, [42, 21, 41, 3, 29], ⟨489, true, (135451/1000000)⟩⟩, ⟨.polynomial 47, [9, 40, 1, 42, 30], ⟨59, true, (27213/200000)⟩⟩, ⟨.polynomial 48, [44, 41, 43, 4, 31], ⟨589, true, (5009/31250)⟩⟩, ⟨.polynomial 50, [56, 38, 54, 17, 10], ⟨568, true, (6327/40000)⟩⟩, ⟨.polynomial 57, [55, 24, 54, 39, 11], ⟨689, true, (143807/1000000)⟩⟩, ⟨.polynomial 51, [23, 3, 48, 13, 10, 59, 38], ⟨479, true, (57713/500000)⟩⟩, ⟨.polynomial 10, [50, 4, 10, 60, 49, 59, 39], ⟨789, true, (75969/500000)⟩⟩]
def state50 : List Endpoint := [⟨789, true, (75969/500000)⟩, ⟨479, true, (57713/500000)⟩, ⟨689, true, (143807/1000000)⟩, ⟨568, true, (6327/40000)⟩, ⟨589, true, (5009/31250)⟩, ⟨59, true, (27213/200000)⟩, ⟨489, true, (135451/1000000)⟩, ⟨15, true, (31713/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [24, 50, 45, 12, 47, 52, 37], ⟨467, true, (49089/500000)⟩⟩, ⟨.polynomial 54, [14, 36, 9, 62, 60, 22, 39], ⟨157, true, (5249/50000)⟩⟩, ⟨.polynomial 58, [60, 40, 4], ⟨69, false, (79961/125000)⟩⟩, ⟨.polynomial 56, [50, 2, 48], ⟨146, true, (142089/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [43, 25, 34, 65, 9, 61], ⟨79, true, (6101/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 46, 0, 36, 20, 25, 53], ⟨457, true, (134867/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 47, 1, 37, 66, 9, 10], ⟨578, true, (23649/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [40, 49, 60, 61, 19, 8, 13], ⟨469, true, (41321/250000)⟩⟩]
def state51 : List Endpoint := [⟨469, true, (41321/250000)⟩, ⟨578, true, (23649/100000)⟩, ⟨457, true, (134867/1000000)⟩, ⟨79, true, (6101/50000)⟩, ⟨146, true, (142089/500000)⟩, ⟨69, false, (79961/125000)⟩, ⟨157, true, (5249/50000)⟩, ⟨467, true, (49089/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨469, true, (41321/250000)⟩, ⟨578, true, (23649/100000)⟩, ⟨457, true, (134867/1000000)⟩, ⟨146, true, (142089/500000)⟩, ⟨157, true, (5249/50000)⟩, ⟨789, true, (75969/500000)⟩, ⟨59, true, (27213/200000)⟩, ⟨18, true, (85711/250000)⟩, ⟨78, true, (155837/500000)⟩, ⟨67, true, (62837/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 4, 6, 8, 13, 21, 38, 39, 40, 42, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68, 69, 70] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 32, [33, 32, 2], ⟨45, true, (320867/1000000)⟩⟩, ⟨.polynomial 33, [16, 33, 2], ⟨78, false, (109401/200000)⟩⟩, ⟨.polynomial 37, [28, 27, 2], ⟨349, true, (87821/250000)⟩⟩, ⟨.polynomial 42, [7, 4, 21], ⟨158, true, (43447/100000)⟩⟩, ⟨.polynomial 45, [35, 34, 10, 11, 18], ⟨15, true, (63429/500000)⟩⟩, ⟨.polynomial 47, [4, 25, 0, 27, 17], ⟨59, true, (136073/1000000)⟩⟩, ⟨.polynomial 48, [29, 26, 28, 2, 18], ⟨589, true, (160309/1000000)⟩⟩, ⟨.polynomial 50, [38, 24, 36, 8, 5], ⟨568, true, (79099/500000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (79099/500000)⟩, ⟨589, true, (160309/1000000)⟩, ⟨59, true, (136073/1000000)⟩, ⟨15, true, (63429/500000)⟩, ⟨158, true, (43447/100000)⟩, ⟨349, true, (87821/250000)⟩, ⟨78, false, (109401/200000)⟩, ⟨45, true, (320867/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [37, 13, 36, 25, 6], ⟨689, true, (143823/1000000)⟩⟩, ⟨.polynomial 53, [12, 33, 28, 6, 30, 34, 22], ⟨467, true, (12273/125000)⟩⟩, ⟨.polynomial 58, [39, 24, 1], ⟨69, false, (79959/125000)⟩⟩, ⟨.polynomial 56, [32, 1, 30], ⟨146, true, (35523/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [27, 13, 20, 44, 6, 40], ⟨79, true, (61011/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [2, 29, 0, 22, 44, 5, 6], ⟨578, true, (236511/1000000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (236511/1000000)⟩, ⟨79, true, (61011/500000)⟩, ⟨146, true, (35523/125000)⟩, ⟨69, false, (79959/125000)⟩, ⟨467, true, (12273/125000)⟩, ⟨689, true, (143823/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-85711/250000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-35523/125000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-155837/500000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-61011/500000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-236511/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨18, true, (85711/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((85711/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (35523/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((35523/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (155837/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((155837/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (61011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((61011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (236511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((236511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(533651/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((213347/500000),(220/251)), ((49271/250000),(592311/1000000)), ((35029/250000),(581301/1000000)), ((435179/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(468049/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(533651/1000000)), ((31/251),(528279/1000000)), ((32027/62500),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((49259/125000),(220/251)), ((31/251),(296653/500000)), ((31/251),(692847/1000000)), ((313149/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(237107/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(10962/15625)⟩, ⟨0,11,false,(237107/500000)⟩, ⟨1,0,false,(553493/1000000)⟩, ⟨1,10,true,(79179/100000)⟩, ⟨1,13,true,(163501/200000)⟩, ⟨2,0,false,(533651/1000000)⟩, ⟨3,1,false,(528279/1000000)⟩, ⟨4,3,true,(262893/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(533651/1000000)), ((31/251),(528279/1000000)), ((32027/62500),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((213347/500000),(220/251)), ((49271/250000),(592311/1000000)), ((35029/250000),(10196/15625)), ((435179/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(237107/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨5,7,true,(79157/500000)⟩, ⟨6,7,false,(592311/1000000)⟩, ⟨7,7,true,(49271/250000)⟩, ⟨8,6,true,(213347/500000)⟩, ⟨9,9,true,(435179/1000000)⟩, ⟨10,8,true,(35029/250000)⟩, ⟨11,8,false,(137249/200000)⟩, ⟨12,8,false,(10196/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(533651/1000000)), ((31/251),(470329/1000000)), ((13009/25000),(220/251)), ((529671/1000000),(220/251)), ((262893/500000),(220/251)), ((529671/1000000),(220/251)), ((213347/500000),(220/251)), ((49271/250000),(592311/1000000)), ((35029/250000),(293723/500000)), ((435179/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(94119/200000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨13,5,true,(262893/500000)⟩, ⟨14,2,true,(13009/25000)⟩, ⟨15,4,true,(262893/500000)⟩, ⟨16,1,false,(470329/1000000)⟩, ⟨16,3,true,(529671/1000000)⟩, ⟨17,8,false,(293723/500000)⟩, ⟨18,5,true,(529671/1000000)⟩, ⟨0,11,false,(94119/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(533651/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((213347/500000),(220/251)), ((49271/250000),(592311/1000000)), ((35029/250000),(116773/200000)), ((435179/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(468049/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup3 : List Cut := [⟨14,2,true,(262893/500000)⟩, ⟨15,4,true,(529671/1000000)⟩, ⟨17,8,false,(116773/200000)⟩, ⟨0,11,false,(468049/1000000)⟩, ⟨4,3,true,(531951/1000000)⟩, ⟨13,5,true,(531951/1000000)⟩, ⟨14,2,true,(529671/1000000)⟩, ⟨15,4,true,(531951/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨17,8,false,(581301/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((8445307185853/125500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((723951519371/62750000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-7258550684027/276100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11160013771/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((31221421/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3416643619909/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((21272856723359/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-19214720193911/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((1265944797/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2213513/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-652673423289/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (468049/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (165698287451629/251000000000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (165464542533349/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (79080947466651/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (13272096207/25000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531951/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (468049/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((468049/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (165698287451629/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((165698287451629/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (117981899/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((117981899/251000000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (3,4,5) true (11727903793/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11727903793/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52041889269/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52041889269/63001000000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (165464542533349/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((165464542533349/251000000000000))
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
    cap_seed hs (0,3,8) true (249451761529/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((249451761529/500000000000))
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
    cap_seed hs (0,3,4) true (52552338431/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52552338431/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    floor_seed hs (5,1,8) true (79080947466651/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-79080947466651/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (13272096207/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13272096207/25000000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (531951/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531951/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (133018101/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-133018101/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10959110731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10959110731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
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
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 64, 77, 72, 16], ⟨37, true, (89279/500000)⟩⟩, ⟨.polynomial 1, [73, 64, 71, 65, 17], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [58, 48, 57, 51, 9], ⟨136, true, (109507/1000000)⟩⟩, ⟨.polynomial 3, [74, 43, 73, 44, 22], ⟨589, true, (55513/500000)⟩⟩, ⟨.polynomial 4, [61, 37, 55, 44, 6], ⟨359, true, (5201/40000)⟩⟩, ⟨.polynomial 5, [61, 38, 54, 47, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [62, 34, 56, 45, 7], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [80, 3, 70, 48, 23], ⟨489, true, (108977/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (108977/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (5201/40000)⟩, ⟨589, true, (55513/500000)⟩, ⟨136, true, (109507/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (89279/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 38, 73, 42, 23], ⟨568, true, (124627/1000000)⟩⟩, ⟨.polynomial 9, [76, 5, 72, 42, 9], ⟨59, true, (108503/1000000)⟩⟩, ⟨.polynomial 10, [55, 0, 53, 82, 54, 81, 32], ⟨789, true, (137777/1000000)⟩⟩, ⟨.polynomial 11, [41, 93, 76, 71, 79, 70, 22], ⟨16, true, (138783/1000000)⟩⟩, ⟨.polynomial 12, [84, 55, 76, 7, 83, 56, 32], ⟨578, true, (18879/125000)⟩⟩, ⟨.polynomial 13, [52, 56, 41, 65, 51, 57, 16], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [96, 5, 73, 85, 94, 55, 24], ⟨46, true, (3589/31250)⟩⟩, ⟨.polynomial 15, [70, 41, 61, 53, 67, 45, 19], ⟨469, true, (117913/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (117913/1000000)⟩, ⟨46, true, (3589/31250)⟩, ⟨478, true, (112813/1000000)⟩, ⟨578, true, (18879/125000)⟩, ⟨16, true, (138783/1000000)⟩, ⟨789, true, (137777/1000000)⟩, ⟨59, true, (108503/1000000)⟩, ⟨568, true, (124627/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 40, 12, 82, 6, 41, 29], ⟨567, true, (96929/1000000)⟩⟩, ⟨.polynomial 17, [74, 44, 59, 61, 73, 49, 23], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 18, [40, 17, 90], ⟨357, false, (604937/1000000)⟩⟩, ⟨.polynomial 19, [4, 84, 55], ⟨48, true, (18803/62500)⟩⟩, ⟨.polynomial 20, [36, 85, 11], ⟨56, false, (164717/250000)⟩⟩, ⟨.polynomial 21, [93, 37, 8], ⟨78, false, (632463/1000000)⟩⟩, ⟨.polynomial 22, [10, 87, 52], ⟨18, true, (324783/1000000)⟩⟩, ⟨.polynomial 23, [78, 69, 7], ⟨349, true, (303913/1000000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (303913/1000000)⟩, ⟨18, true, (324783/1000000)⟩, ⟨78, false, (632463/1000000)⟩, ⟨56, false, (164717/250000)⟩, ⟨48, true, (18803/62500)⟩, ⟨357, false, (604937/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨567, true, (96929/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 71, 54], ⟨138, true, (295507/1000000)⟩⟩, ⟨.polynomial 25, [64, 11, 53], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 26, [61, 13, 54], ⟨158, true, (42129/125000)⟩⟩, ⟨.polynomial 27, [72, 5], ⟨38, true, (10651/100000)⟩⟩, ⟨.polynomial 28, [73, 9], ⟨358, true, (114017/1000000)⟩⟩, ⟨.polynomial 29, [83, 38], ⟨357, true, (151059/1000000)⟩⟩, ⟨.polynomial 30, [92], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 31, [87], ⟨145, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (151059/1000000)⟩, ⟨358, true, (114017/1000000)⟩, ⟨38, true, (10651/100000)⟩, ⟨158, true, (42129/125000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (295507/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [54, 2, 104, 31, 12, 85, 73], ⟨478, true, (128821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [53, 77, 31, 32, 104, 4, 29], ⟨578, true, (175989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 70, 99, 19, 117, 96, 95], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [52, 71, 100, 20, 53, 36], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [15, 19, 102, 108, 103, 69, 65], ⟨179, true, (59627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [53, 3, 101, 109, 53], ⟨78, false, (303753/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [54, 4, 102, 110, 28, 101], ⟨79, true, (54087/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [55, 5, 103, 111, 62, 48, 92], ⟨347, false, (619581/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, false, (619581/1000000)⟩, ⟨79, true, (54087/500000)⟩, ⟨78, false, (303753/500000)⟩, ⟨179, true, (59627/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (175989/1000000)⟩, ⟨478, true, (128821/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, false, (619581/1000000)⟩, ⟨79, true, (54087/500000)⟩, ⟨78, false, (303753/500000)⟩, ⟨179, true, (59627/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (175989/1000000)⟩, ⟨478, true, (128821/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (114017/1000000)⟩, ⟨38, true, (10651/100000)⟩, ⟨158, true, (42129/125000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (295507/1000000)⟩, ⟨349, true, (303913/1000000)⟩, ⟨18, true, (324783/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨16, true, (138783/1000000)⟩, ⟨789, true, (137777/1000000)⟩, ⟨59, true, (108503/1000000)⟩, ⟨489, true, (108977/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (5201/40000)⟩, ⟨589, true, (55513/500000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (165698287451629/251000000000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13272096207/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 22, 28, 29, 30, 32, 33, 34, 35, 36, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 68, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 91, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 109, 111, 112, 114, 115, 116, 118, 119, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [40, 6, 74, 80, 44, 10], ⟨357, false, (492397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [41, 7, 75, 81, 44, 31], ⟨378, false, (436783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [41, 51, 77, 20, 79, 39], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [42, 52, 78, 21, 86, 61, 60], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [43, 53, 79, 22, 83, 16], ⟨568, true, (6367/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [44, 54, 80, 23, 43, 31], ⟨169, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 52, 7, 82, 89, 2, 62], ⟨457, true, (62067/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [4, 53, 8, 83, 86, 2, 32], ⟨578, true, (3947/20000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (3947/20000)⟩, ⟨457, true, (62067/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨568, true, (6367/50000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (436783/1000000)⟩, ⟨357, false, (492397/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [10, 55, 83, 84, 91, 1, 65], ⟨456, true, (126239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [11, 56, 84, 85, 82, 28], ⟨689, true, (31833/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [45, 63, 80, 81, 96, 92, 26], ⟨16, true, (15187/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [46, 64, 81, 82, 96, 92, 85], ⟨67, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 67, 34, 78, 100, 99, 98], ⟨27, true, (52049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 68, 35, 79, 37, 69, 64], ⟨579, true, (3029/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [14, 68, 77, 81, 102, 101, 1], ⟨26, true, (1669/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [15, 69, 78, 82, 83, 37], ⟨136, true, (3819/31250)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (3819/31250)⟩, ⟨26, true, (1669/15625)⟩, ⟨579, true, (3029/31250)⟩, ⟨27, true, (52049/500000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨16, true, (15187/100000)⟩, ⟨689, true, (31833/250000)⟩, ⟨456, true, (126239/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [14, 63, 78, 79, 31, 33, 37], ⟨469, true, (145239/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [21, 67, 71, 72, 104, 103, 2], ⟨27, true, (106353/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 66, 25, 73, 86, 32], ⟨137, true, (122211/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [13, 65, 22, 69, 32, 72, 40], ⟨478, true, (128991/1000000)⟩⟩, ⟨.polynomial 32, [101, 100, 13], ⟨45, true, (155067/500000)⟩⟩, ⟨.polynomial 33, [61, 101, 13], ⟨78, false, (117229/200000)⟩⟩, ⟨.polynomial 34, [11, 97, 71], ⟨18, true, (33787/100000)⟩⟩, ⟨.polynomial 35, [11, 98, 70], ⟨78, true, (305209/1000000)⟩⟩]
def state7 : List Endpoint := [⟨78, true, (305209/1000000)⟩, ⟨18, true, (33787/100000)⟩, ⟨78, false, (117229/200000)⟩, ⟨45, true, (155067/500000)⟩, ⟨478, true, (128991/1000000)⟩, ⟨137, true, (122211/1000000)⟩, ⟨27, true, (106353/1000000)⟩, ⟨469, true, (145239/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨78, true, (305209/1000000)⟩, ⟨18, true, (33787/100000)⟩, ⟨78, false, (117229/200000)⟩, ⟨45, true, (155067/500000)⟩, ⟨478, true, (128991/1000000)⟩, ⟨137, true, (122211/1000000)⟩, ⟨27, true, (106353/1000000)⟩, ⟨469, true, (145239/1000000)⟩, ⟨136, true, (3819/31250)⟩, ⟨26, true, (1669/15625)⟩, ⟨579, true, (3029/31250)⟩, ⟨67, true, (119209/1000000)⟩, ⟨689, true, (31833/250000)⟩, ⟨456, true, (126239/1000000)⟩, ⟨578, true, (3947/20000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492397/1000000)⟩, ⟨179, true, (59627/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (10651/100000)⟩, ⟨789, true, (137777/1000000)⟩, ⟨59, true, (108503/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (165698287451629/251000000000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (13272096207/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 23, 27, 28, 29, 32, 33, 35, 43, 44, 47, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [20, 67, 63], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 37, [64, 58, 8], ⟨349, true, (331239/1000000)⟩⟩, ⟨.polynomial 38, [10, 60, 48], ⟨138, true, (19263/62500)⟩⟩, ⟨.polynomial 39, [8, 58, 21], ⟨139, true, (66893/200000)⟩⟩, ⟨.polynomial 40, [62, 61, 16], ⟨389, true, (78333/250000)⟩⟩, ⟨.polynomial 41, [56, 9, 50], ⟨148, true, (314991/1000000)⟩⟩, ⟨.polynomial 42, [55, 20, 51], ⟨158, true, (7667/20000)⟩⟩, ⟨.polynomial 43, [54, 25, 50], ⟨169, true, (152627/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (152627/500000)⟩, ⟨158, true, (7667/20000)⟩, ⟨148, true, (314991/1000000)⟩, ⟨389, true, (78333/250000)⟩, ⟨139, true, (66893/200000)⟩, ⟨138, true, (19263/62500)⟩, ⟨349, true, (331239/1000000)⟩, ⟨234, true, (75493/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [53, 26, 32], ⟨189, true, (350031/1000000)⟩⟩, ⟨.polynomial 0, [86, 9, 32, 83, 46], ⟨37, true, (195839/1000000)⟩⟩, ⟨.polynomial 45, [83, 81, 35, 11, 46], ⟨15, true, (57731/500000)⟩⟩, ⟨.polynomial 1, [85, 80, 36, 11, 48], ⟨79, true, (111419/1000000)⟩⟩, ⟨.polynomial 46, [65, 38, 64, 6, 33], ⟨489, true, (6503/50000)⟩⟩, ⟨.polynomial 47, [16, 61, 2, 65, 34], ⟨59, true, (129347/1000000)⟩⟩, ⟨.polynomial 4, [79, 62, 74, 66, 35], ⟨359, true, (198883/1000000)⟩⟩, ⟨.polynomial 48, [68, 63, 67, 8, 36], ⟨589, true, (144773/1000000)⟩⟩]
def state9 : List Endpoint := [⟨589, true, (144773/1000000)⟩, ⟨359, true, (198883/1000000)⟩, ⟨59, true, (129347/1000000)⟩, ⟨489, true, (6503/50000)⟩, ⟨79, true, (111419/1000000)⟩, ⟨15, true, (57731/500000)⟩, ⟨37, true, (195839/1000000)⟩, ⟨189, true, (350031/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [94, 80, 92, 38, 51], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 5, [81, 65, 13, 71, 47], ⟨149, true, (24153/200000)⟩⟩, ⟨.polynomial 50, [91, 62, 88, 32, 20], ⟨568, true, (8839/62500)⟩⟩, ⟨.polynomial 51, [81, 5, 74, 22, 17, 93, 60], ⟨479, true, (4369/40000)⟩⟩, ⟨.polynomial 52, [65, 97, 76, 9, 17, 94, 57], ⟨137, true, (25137/200000)⟩⟩, ⟨.polynomial 10, [77, 7, 16, 95, 76, 94, 62], ⟨789, true, (29611/200000)⟩⟩, ⟨.polynomial 13, [73, 17, 67, 20, 16, 77, 49], ⟨478, true, (32333/250000)⟩⟩, ⟨.polynomial 53, [24, 33, 14, 97, 94, 37, 59], ⟨157, true, (95443/1000000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (95443/1000000)⟩, ⟨478, true, (32333/250000)⟩, ⟨789, true, (29611/200000)⟩, ⟨137, true, (25137/200000)⟩, ⟨479, true, (4369/40000)⟩, ⟨568, true, (8839/62500)⟩, ⟨149, true, (24153/200000)⟩, ⟨13, true, (81223/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [103, 5, 91, 97, 33, 77, 57], ⟨46, true, (5997/50000)⟩⟩, ⟨.polynomial 54, [88, 70, 84, 19, 87, 71, 53], ⟨467, true, (4839/50000)⟩⟩, ⟨.polynomial 16, [99, 69, 10, 37, 12, 70, 62], ⟨567, true, (2141/20000)⟩⟩, ⟨.polynomial 20, [64, 97, 8], ⟨56, false, (642071/1000000)⟩⟩, ⟨.polynomial 55, [91, 87, 2], ⟨347, true, (14139/50000)⟩⟩, ⟨.polynomial 25, [80, 6, 74], ⟨148, true, (78833/250000)⟩⟩, ⟨.polynomial 28, [86, 47], ⟨358, true, (144709/1000000)⟩⟩, ⟨.polynomial 30, [30], ⟨123, true, (75493/250000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (75493/250000)⟩, ⟨358, true, (144709/1000000)⟩, ⟨148, true, (78833/250000)⟩, ⟨347, true, (14139/50000)⟩, ⟨56, false, (642071/1000000)⟩, ⟨567, true, (2141/20000)⟩, ⟨467, true, (4839/50000)⟩, ⟨46, true, (5997/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [71, 87, 20, 22, 105, 1, 16], ⟨578, true, (102793/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [71, 83, 103, 8, 113, 32, 101], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 7, 45, 108, 105, 82, 26], ⟨179, true, (123743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [72, 2, 35, 109, 72], ⟨78, false, (577909/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [73, 3, 36, 110, 22, 105], ⟨79, true, (118677/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [74, 4, 37, 111, 79, 69, 98], ⟨347, false, (304333/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 5, 38, 112, 78, 67], ⟨378, false, (5449/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 82, 2, 50, 42, 52, 91], ⟨457, true, (130221/1000000)⟩⟩]
def state12 : List Endpoint := [⟨457, true, (130221/1000000)⟩, ⟨378, false, (5449/12500)⟩, ⟨347, false, (304333/500000)⟩, ⟨79, true, (118677/1000000)⟩, ⟨78, false, (577909/1000000)⟩, ⟨179, true, (123743/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨578, true, (102793/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨457, true, (130221/1000000)⟩, ⟨378, false, (5449/12500)⟩, ⟨347, false, (304333/500000)⟩, ⟨79, true, (118677/1000000)⟩, ⟨78, false, (577909/1000000)⟩, ⟨179, true, (123743/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨148, true, (78833/250000)⟩, ⟨347, true, (14139/50000)⟩, ⟨467, true, (4839/50000)⟩, ⟨157, true, (95443/1000000)⟩, ⟨789, true, (29611/200000)⟩, ⟨137, true, (25137/200000)⟩, ⟨479, true, (4369/40000)⟩, ⟨568, true, (8839/62500)⟩, ⟨149, true, (24153/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (144773/1000000)⟩, ⟨359, true, (198883/1000000)⟩, ⟨59, true, (129347/1000000)⟩, ⟨489, true, (6503/50000)⟩, ⟨349, true, (331239/1000000)⟩, ⟨78, true, (305209/1000000)⟩, ⟨18, true, (33787/100000)⟩, ⟨45, true, (155067/500000)⟩, ⟨27, true, (106353/1000000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (165698287451629/251000000000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 38, 40, 41, 43, 46, 51, 55, 56, 59, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [29, 47, 3, 27, 73, 15, 18], ⟨578, true, (221283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 49, 71, 28, 26, 1, 57], ⟨456, true, (33483/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 50, 72, 29, 71, 14], ⟨689, true, (135507/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [42, 56, 69, 70, 29, 78, 26], ⟨67, true, (7799/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 58, 17, 13, 23, 59, 56], ⟨579, true, (52117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [7, 15, 67, 69, 85, 84, 31], ⟨26, true, (107409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [8, 16, 68, 70, 71, 19], ⟨136, true, (62621/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [8, 55, 68, 69, 24, 79, 31], ⟨16, true, (20007/125000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (20007/125000)⟩, ⟨136, true, (62621/500000)⟩, ⟨26, true, (107409/1000000)⟩, ⟨579, true, (52117/500000)⟩, ⟨67, true, (7799/62500)⟩, ⟨689, true, (135507/1000000)⟩, ⟨456, true, (33483/250000)⟩, ⟨578, true, (221283/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [9, 56, 69, 70, 30, 22, 29], ⟨469, true, (80517/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [39, 60, 19, 63, 88, 87, 3], ⟨27, true, (106437/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [38, 57, 15, 61, 18, 63, 31], ⟨478, true, (135093/1000000)⟩⟩, ⟨.polynomial 32, [86, 85, 11], ⟨45, true, (316221/1000000)⟩⟩, ⟨.polynomial 33, [54, 86, 11], ⟨78, false, (140553/250000)⟩⟩, ⟨.polynomial 34, [5, 83, 63], ⟨18, true, (43257/125000)⟩⟩, ⟨.polynomial 35, [10, 84, 62], ⟨78, true, (4856/15625)⟩⟩, ⟨.polynomial 36, [21, 82, 79], ⟨234, true, (304809/1000000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (304809/1000000)⟩, ⟨78, true, (4856/15625)⟩, ⟨18, true, (43257/125000)⟩, ⟨78, false, (140553/250000)⟩, ⟨45, true, (316221/1000000)⟩, ⟨478, true, (135093/1000000)⟩, ⟨27, true, (106437/1000000)⟩, ⟨469, true, (80517/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 56, [52, 80, 9], ⟨146, false, (658253/1000000)⟩⟩, ⟨.polynomial 37, [81, 77, 8], ⟨349, true, (173517/500000)⟩⟩, ⟨.polynomial 38, [11, 79, 68], ⟨138, true, (155621/500000)⟩⟩, ⟨.polynomial 39, [32, 77, 24], ⟨139, true, (85607/250000)⟩⟩, ⟨.polynomial 40, [81, 80, 17], ⟨389, true, (321507/1000000)⟩⟩, ⟨.polynomial 41, [75, 10, 70], ⟨148, true, (321093/1000000)⟩⟩, ⟨.polynomial 42, [33, 21, 71], ⟨158, true, (204863/500000)⟩⟩, ⟨.polynomial 43, [74, 28, 70], ⟨169, true, (309743/1000000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (309743/1000000)⟩, ⟨158, true, (204863/500000)⟩, ⟨148, true, (321093/1000000)⟩, ⟨389, true, (321507/1000000)⟩, ⟨139, true, (85607/250000)⟩, ⟨138, true, (155621/500000)⟩, ⟨349, true, (173517/500000)⟩, ⟨146, false, (658253/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [73, 29, 36], ⟨189, true, (182399/500000)⟩⟩, ⟨.polynomial 45, [98, 96, 45, 11, 66], ⟨15, true, (24941/200000)⟩⟩, ⟨.polynomial 46, [82, 42, 81, 4, 57], ⟨489, true, (13429/100000)⟩⟩, ⟨.polynomial 47, [15, 79, 1, 82, 58], ⟨59, true, (67003/500000)⟩⟩, ⟨.polynomial 48, [84, 80, 83, 5, 59], ⟨589, true, (152789/1000000)⟩⟩, ⟨.polynomial 49, [107, 94, 105, 36, 69], ⟨13, true, (84879/500000)⟩⟩, ⟨.polynomial 5, [95, 82, 10, 87, 65], ⟨149, true, (121887/1000000)⟩⟩, ⟨.polynomial 50, [104, 79, 101, 30, 18], ⟨568, true, (37851/250000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (37851/250000)⟩, ⟨149, true, (121887/1000000)⟩, ⟨13, true, (84879/500000)⟩, ⟨589, true, (152789/1000000)⟩, ⟨59, true, (67003/500000)⟩, ⟨489, true, (13429/100000)⟩, ⟨15, true, (24941/200000)⟩, ⟨189, true, (182399/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨568, true, (37851/250000)⟩, ⟨149, true, (121887/1000000)⟩, ⟨13, true, (84879/500000)⟩, ⟨589, true, (152789/1000000)⟩, ⟨59, true, (67003/500000)⟩, ⟨489, true, (13429/100000)⟩, ⟨15, true, (24941/200000)⟩, ⟨189, true, (182399/500000)⟩, ⟨169, true, (309743/1000000)⟩, ⟨148, true, (321093/1000000)⟩, ⟨389, true, (321507/1000000)⟩, ⟨138, true, (155621/500000)⟩, ⟨349, true, (173517/500000)⟩, ⟨146, false, (658253/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (4856/15625)⟩, ⟨18, true, (43257/125000)⟩, ⟨78, false, (140553/250000)⟩, ⟨45, true, (316221/1000000)⟩, ⟨27, true, (106437/1000000)⟩, ⟨26, true, (107409/1000000)⟩, ⟨579, true, (52117/500000)⟩, ⟨67, true, (7799/62500)⟩, ⟨456, true, (33483/250000)⟩, ⟨578, true, (221283/1000000)⟩, ⟨347, true, (14139/50000)⟩, ⟨789, true, (29611/200000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (165698287451629/251000000000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 30, 31, 41, 44, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 57, [67, 26, 66, 45, 17], ⟨689, true, (139291/1000000)⟩⟩, ⟨.polynomial 51, [26, 5, 56, 19, 13, 72, 43], ⟨479, true, (14201/125000)⟩⟩, ⟨.polynomial 52, [48, 76, 58, 8, 13, 73, 41], ⟨137, true, (128949/1000000)⟩⟩, ⟨.polynomial 10, [59, 7, 13, 74, 58, 73, 45], ⟨789, true, (30081/200000)⟩⟩, ⟨.polynomial 53, [20, 25, 11, 75, 72, 28, 42], ⟨157, true, (103339/1000000)⟩⟩, ⟨.polynomial 14, [81, 5, 69, 75, 25, 58, 40], ⟨46, true, (122109/1000000)⟩⟩, ⟨.polynomial 54, [67, 52, 65, 15, 31, 53, 36], ⟨467, true, (98173/1000000)⟩⟩, ⟨.polynomial 16, [77, 51, 10, 29, 11, 52, 45], ⟨567, true, (109607/1000000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (109607/1000000)⟩, ⟨467, true, (98173/1000000)⟩, ⟨46, true, (122109/1000000)⟩, ⟨157, true, (103339/1000000)⟩, ⟨789, true, (30081/200000)⟩, ⟨137, true, (128949/1000000)⟩, ⟨479, true, (14201/125000)⟩, ⟨689, true, (139291/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [47, 75, 8], ⟨56, false, (632091/1000000)⟩⟩, ⟨.polynomial 58, [76, 47, 8], ⟨69, false, (161051/250000)⟩⟩, ⟨.polynomial 55, [71, 69, 3], ⟨347, true, (284173/1000000)⟩⟩, ⟨.polynomial 30, [25], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [52, 62, 79, 6, 89, 26, 77], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 5, 35, 84, 81, 62, 21], ⟨179, true, (124889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [53, 38, 29, 85, 18, 80], ⟨79, true, (121151/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [54, 39, 30, 86, 58, 49, 75], ⟨347, false, (75793/125000)⟩⟩]
def state18 : List Endpoint := [⟨347, false, (75793/125000)⟩, ⟨79, true, (121151/1000000)⟩, ⟨179, true, (124889/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨347, true, (284173/1000000)⟩, ⟨69, false, (161051/250000)⟩, ⟨56, false, (632091/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [55, 40, 31, 87, 57, 47], ⟨378, false, (54467/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 61, 2, 39, 35, 40, 69], ⟨457, true, (66461/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 62, 3, 40, 88, 18, 21], ⟨578, true, (230003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [36, 64, 86, 41, 37, 1, 72], ⟨456, true, (8533/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [37, 65, 87, 42, 86, 16], ⟨689, true, (139679/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [57, 71, 84, 85, 40, 93, 36], ⟨67, true, (125581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 15, 81, 83, 99, 98, 41], ⟨26, true, (107477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 16, 82, 84, 85, 20], ⟨136, true, (63111/500000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (63111/500000)⟩, ⟨26, true, (107477/1000000)⟩, ⟨67, true, (125581/1000000)⟩, ⟨689, true, (139679/1000000)⟩, ⟨456, true, (8533/62500)⟩, ⟨578, true, (230003/1000000)⟩, ⟨457, true, (66461/500000)⟩, ⟨378, false, (54467/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 69, 82, 83, 26, 93, 40], ⟨16, true, (2553/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 70, 83, 84, 37, 23, 30], ⟨469, true, (83921/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [39, 74, 19, 77, 102, 101, 3], ⟨27, true, (53241/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [54, 71, 13, 75, 36, 77, 32], ⟨478, true, (27343/200000)⟩⟩, ⟨.polynomial 32, [100, 99, 10], ⟨45, true, (159461/500000)⟩⟩, ⟨.polynomial 33, [68, 100, 10], ⟨78, false, (138373/250000)⟩⟩, ⟨.polynomial 34, [5, 97, 77], ⟨18, true, (21837/62500)⟩⟩, ⟨.polynomial 35, [9, 98, 76], ⟨78, true, (311581/1000000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (311581/1000000)⟩, ⟨18, true, (21837/62500)⟩, ⟨78, false, (138373/250000)⟩, ⟨45, true, (159461/500000)⟩, ⟨478, true, (27343/200000)⟩, ⟨27, true, (53241/500000)⟩, ⟨469, true, (83921/500000)⟩, ⟨16, true, (2553/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨78, true, (311581/1000000)⟩, ⟨18, true, (21837/62500)⟩, ⟨78, false, (138373/250000)⟩, ⟨45, true, (159461/500000)⟩, ⟨478, true, (27343/200000)⟩, ⟨27, true, (53241/500000)⟩, ⟨469, true, (83921/500000)⟩, ⟨136, true, (63111/500000)⟩, ⟨26, true, (107477/1000000)⟩, ⟨67, true, (125581/1000000)⟩, ⟨689, true, (139679/1000000)⟩, ⟨456, true, (8533/62500)⟩, ⟨578, true, (230003/1000000)⟩, ⟨179, true, (124889/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨347, true, (284173/1000000)⟩, ⟨157, true, (103339/1000000)⟩, ⟨789, true, (30081/200000)⟩, ⟨137, true, (128949/1000000)⟩, ⟨149, true, (121887/1000000)⟩, ⟨59, true, (67003/500000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (165698287451629/251000000000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 27, 28, 29, 33, 36, 53, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [14, 60, 57], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 56, [30, 58, 8], ⟨146, false, (657273/1000000)⟩⟩, ⟨.polynomial 37, [59, 55, 8], ⟨349, true, (176921/500000)⟩⟩, ⟨.polynomial 38, [10, 57, 46], ⟨138, true, (156111/500000)⟩⟩, ⟨.polynomial 39, [23, 55, 17], ⟨139, true, (173419/500000)⟩⟩, ⟨.polynomial 40, [59, 58, 15], ⟨389, true, (325679/1000000)⟩⟩, ⟨.polynomial 41, [53, 10, 48], ⟨148, true, (64543/200000)⟩⟩, ⟨.polynomial 42, [24, 19, 49], ⟨158, true, (213171/500000)⟩⟩]
def state21 : List Endpoint := [⟨158, true, (213171/500000)⟩, ⟨148, true, (64543/200000)⟩, ⟨389, true, (325679/1000000)⟩, ⟨139, true, (173419/500000)⟩, ⟨138, true, (156111/500000)⟩, ⟨349, true, (176921/500000)⟩, ⟨146, false, (657273/1000000)⟩, ⟨234, true, (7629/25000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [52, 21, 48], ⟨169, true, (310889/1000000)⟩⟩, ⟨.polynomial 44, [51, 22, 27], ⟨189, true, (184147/500000)⟩⟩, ⟨.polynomial 45, [76, 74, 31, 11, 44], ⟨15, true, (63527/500000)⟩⟩, ⟨.polynomial 46, [60, 31, 59, 4, 35], ⟨489, true, (33781/250000)⟩⟩, ⟨.polynomial 47, [15, 57, 1, 60, 36], ⟨59, true, (135541/1000000)⟩⟩, ⟨.polynomial 48, [62, 58, 61, 5, 37], ⟨589, true, (157839/1000000)⟩⟩, ⟨.polynomial 49, [85, 72, 83, 29, 47], ⟨13, true, (170661/1000000)⟩⟩, ⟨.polynomial 5, [73, 60, 10, 65, 43], ⟨149, true, (122509/1000000)⟩⟩]
def state22 : List Endpoint := [⟨149, true, (122509/1000000)⟩, ⟨13, true, (170661/1000000)⟩, ⟨589, true, (157839/1000000)⟩, ⟨59, true, (135541/1000000)⟩, ⟨489, true, (33781/250000)⟩, ⟨15, true, (63527/500000)⟩, ⟨189, true, (184147/500000)⟩, ⟨169, true, (310889/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [82, 57, 79, 28, 18], ⟨568, true, (77627/500000)⟩⟩, ⟨.polynomial 57, [80, 35, 79, 58, 19], ⟨689, true, (3547/25000)⟩⟩, ⟨.polynomial 51, [34, 5, 69, 21, 15, 85, 56], ⟨479, true, (115327/1000000)⟩⟩, ⟨.polynomial 52, [61, 89, 71, 8, 15, 86, 54], ⟨137, true, (129801/1000000)⟩⟩, ⟨.polynomial 10, [72, 7, 14, 87, 71, 86, 58], ⟨789, true, (151337/1000000)⟩⟩, ⟨.polynomial 53, [22, 43, 11, 88, 85, 33, 55], ⟨157, true, (13129/125000)⟩⟩, ⟨.polynomial 14, [94, 5, 82, 88, 30, 71, 53], ⟨46, true, (122927/1000000)⟩⟩, ⟨.polynomial 54, [80, 65, 78, 16, 39, 66, 49], ⟨467, true, (98597/1000000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (98597/1000000)⟩, ⟨46, true, (122927/1000000)⟩, ⟨157, true, (13129/125000)⟩, ⟨789, true, (151337/1000000)⟩, ⟨137, true, (129801/1000000)⟩, ⟨479, true, (115327/1000000)⟩, ⟨689, true, (3547/25000)⟩, ⟨568, true, (77627/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 16, [90, 64, 10, 33, 11, 65, 58], ⟨567, true, (13829/125000)⟩⟩, ⟨.polynomial 20, [60, 88, 8], ⟨56, false, (628241/1000000)⟩⟩, ⟨.polynomial 58, [89, 60, 8], ⟨69, false, (128323/200000)⟩⟩, ⟨.polynomial 55, [84, 82, 3], ⟨347, true, (284597/1000000)⟩⟩, ⟨.polynomial 59, [75, 4, 72], ⟨146, true, (284597/1000000)⟩⟩, ⟨.polynomial 30, [28], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [66, 76, 93, 7, 103, 29, 91], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 40, 98, 95, 76, 22], ⟨179, true, (62627/500000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (62627/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨146, true, (284597/1000000)⟩, ⟨347, true, (284597/1000000)⟩, ⟨69, false, (128323/200000)⟩, ⟨56, false, (628241/1000000)⟩, ⟨567, true, (13829/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 44, 32, 99, 19, 94], ⟨79, true, (121819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [68, 45, 33, 100, 72, 63, 89], ⟨347, false, (151503/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [69, 46, 34, 101, 71, 61], ⟨378, false, (43571/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 75, 2, 44, 38, 46, 83], ⟨457, true, (134011/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 76, 3, 45, 102, 19, 22], ⟨578, true, (233849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 78, 100, 46, 40, 1, 86], ⟨456, true, (137851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [40, 79, 101, 47, 100, 17], ⟨689, true, (35509/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [71, 85, 98, 99, 44, 107, 39], ⟨67, true, (1257/10000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (1257/10000)⟩, ⟨689, true, (35509/250000)⟩, ⟨456, true, (137851/1000000)⟩, ⟨578, true, (233849/1000000)⟩, ⟨457, true, (134011/1000000)⟩, ⟨378, false, (43571/100000)⟩, ⟨347, false, (151503/250000)⟩, ⟨79, true, (121819/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨67, true, (1257/10000)⟩, ⟨689, true, (35509/250000)⟩, ⟨456, true, (137851/1000000)⟩, ⟨578, true, (233849/1000000)⟩, ⟨457, true, (134011/1000000)⟩, ⟨378, false, (43571/100000)⟩, ⟨347, false, (151503/250000)⟩, ⟨179, true, (62627/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨146, true, (284597/1000000)⟩, ⟨347, true, (284597/1000000)⟩, ⟨467, true, (98597/1000000)⟩, ⟨157, true, (13129/125000)⟩, ⟨789, true, (151337/1000000)⟩, ⟨137, true, (129801/1000000)⟩, ⟨479, true, (115327/1000000)⟩, ⟨149, true, (122509/1000000)⟩, ⟨13, true, (170661/1000000)⟩, ⟨59, true, (135541/1000000)⟩, ⟨489, true, (33781/250000)⟩, ⟨148, true, (64543/200000)⟩, ⟨349, true, (176921/500000)⟩, ⟨146, false, (657273/1000000)⟩, ⟨18, true, (21837/62500)⟩, ⟨27, true, (53241/500000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21, 24, 25, 27, 28, 33, 37, 38, 41, 45, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 12, 58, 60, 76, 75, 25], ⟨26, true, (107491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 13, 59, 61, 62, 16], ⟨136, true, (63211/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 46, 59, 60, 20, 70, 26], ⟨16, true, (164301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 47, 60, 61, 25, 19, 23], ⟨469, true, (85231/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 51, 16, 54, 79, 78, 3], ⟨27, true, (13313/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [32, 48, 12, 52, 26, 54, 25], ⟨478, true, (137113/1000000)⟩⟩, ⟨.polynomial 32, [77, 76, 10], ⟨45, true, (320011/1000000)⟩⟩, ⟨.polynomial 33, [45, 77, 10], ⟨78, false, (274823/500000)⟩⟩]
def state26 : List Endpoint := [⟨78, false, (274823/500000)⟩, ⟨45, true, (320011/1000000)⟩, ⟨478, true, (137113/1000000)⟩, ⟨27, true, (13313/125000)⟩, ⟨469, true, (85231/500000)⟩, ⟨16, true, (164301/1000000)⟩, ⟨136, true, (63211/500000)⟩, ⟨26, true, (107491/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [5, 74, 54], ⟨18, true, (350301/1000000)⟩⟩, ⟨.polynomial 35, [9, 75, 53], ⟨78, true, (3117/10000)⟩⟩, ⟨.polynomial 36, [18, 73, 70], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 56, [43, 71, 9], ⟨146, false, (657073/1000000)⟩⟩, ⟨.polynomial 37, [72, 68, 8], ⟨349, true, (178231/500000)⟩⟩, ⟨.polynomial 38, [11, 70, 59], ⟨138, true, (156211/500000)⟩⟩, ⟨.polynomial 39, [29, 68, 21], ⟨139, true, (69611/200000)⟩⟩, ⟨.polynomial 40, [72, 71, 16], ⟨389, true, (82009/250000)⟩⟩]
def state27 : List Endpoint := [⟨389, true, (82009/250000)⟩, ⟨139, true, (69611/200000)⟩, ⟨138, true, (156211/500000)⟩, ⟨349, true, (178231/500000)⟩, ⟨146, false, (657073/1000000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (3117/10000)⟩, ⟨18, true, (350301/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [66, 10, 61], ⟨148, true, (323113/1000000)⟩⟩, ⟨.polynomial 42, [30, 20, 62], ⟨158, true, (431881/1000000)⟩⟩, ⟨.polynomial 43, [65, 25, 61], ⟨169, true, (155627/500000)⟩⟩, ⟨.polynomial 44, [64, 26, 33], ⟨189, true, (369591/1000000)⟩⟩, ⟨.polynomial 45, [89, 87, 39, 11, 57], ⟨15, true, (127807/1000000)⟩⟩, ⟨.polynomial 46, [73, 38, 72, 4, 49], ⟨489, true, (67717/500000)⟩⟩, ⟨.polynomial 47, [15, 70, 1, 73, 50], ⟨59, true, (136101/1000000)⟩⟩, ⟨.polynomial 48, [75, 71, 74, 5, 51], ⟨589, true, (79761/500000)⟩⟩]
def state28 : List Endpoint := [⟨589, true, (79761/500000)⟩, ⟨59, true, (136101/1000000)⟩, ⟨489, true, (67717/500000)⟩, ⟨15, true, (127807/1000000)⟩, ⟨189, true, (369591/1000000)⟩, ⟨169, true, (155627/500000)⟩, ⟨158, true, (431881/1000000)⟩, ⟨148, true, (323113/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [98, 85, 96, 33, 60], ⟨13, true, (170773/1000000)⟩⟩, ⟨.polynomial 5, [86, 73, 10, 78, 56], ⟨149, true, (3067/25000)⟩⟩, ⟨.polynomial 50, [95, 70, 92, 29, 18], ⟨568, true, (156991/1000000)⟩⟩, ⟨.polynomial 57, [93, 41, 92, 71, 19], ⟨689, true, (14303/100000)⟩⟩, ⟨.polynomial 51, [39, 5, 82, 21, 15, 98, 69], ⟨479, true, (1812/15625)⟩⟩, ⟨.polynomial 52, [74, 102, 84, 8, 15, 99, 67], ⟨137, true, (65031/500000)⟩⟩, ⟨.polynomial 10, [85, 7, 14, 100, 84, 99, 71], ⟨789, true, (30353/200000)⟩⟩, ⟨.polynomial 60, [41, 85, 78, 18, 81, 87, 60], ⟨467, true, (49469/500000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (49469/500000)⟩, ⟨789, true, (30353/200000)⟩, ⟨137, true, (65031/500000)⟩, ⟨479, true, (1812/15625)⟩, ⟨689, true, (14303/100000)⟩, ⟨568, true, (156991/1000000)⟩, ⟨149, true, (3067/25000)⟩, ⟨13, true, (170773/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨467, true, (49469/500000)⟩, ⟨789, true, (30353/200000)⟩, ⟨137, true, (65031/500000)⟩, ⟨479, true, (1812/15625)⟩, ⟨689, true, (14303/100000)⟩, ⟨568, true, (156991/1000000)⟩, ⟨149, true, (3067/25000)⟩, ⟨13, true, (170773/1000000)⟩, ⟨589, true, (79761/500000)⟩, ⟨59, true, (136101/1000000)⟩, ⟨489, true, (67717/500000)⟩, ⟨189, true, (369591/1000000)⟩, ⟨169, true, (155627/500000)⟩, ⟨148, true, (323113/1000000)⟩, ⟨349, true, (178231/500000)⟩, ⟨146, false, (657073/1000000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (3117/10000)⟩, ⟨18, true, (350301/1000000)⟩, ⟨78, false, (274823/500000)⟩, ⟨45, true, (320011/1000000)⟩, ⟨27, true, (13313/125000)⟩, ⟨26, true, (107491/1000000)⟩, ⟨67, true, (1257/10000)⟩, ⟨456, true, (137851/1000000)⟩, ⟨578, true, (233849/1000000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨258, false, (52041889269/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 19, 20, 21, 22, 23, 24, 25, 27, 31, 32, 34, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [18, 26, 11, 70, 67, 25, 37], ⟨157, true, (52843/500000)⟩⟩, ⟨.polynomial 14, [76, 6, 64, 70, 23, 53, 35], ⟨46, true, (61647/500000)⟩⟩, ⟨.polynomial 16, [71, 45, 10, 25, 11, 46, 39], ⟨567, true, (55477/500000)⟩⟩, ⟨.polynomial 20, [41, 69, 8], ⟨56, false, (78313/125000)⟩⟩, ⟨.polynomial 58, [70, 41, 8], ⟨69, false, (128093/200000)⟩⟩, ⟨.polynomial 55, [65, 63, 5], ⟨347, true, (142469/500000)⟩⟩, ⟨.polynomial 59, [56, 6, 53], ⟨146, true, (142469/500000)⟩⟩, ⟨.polynomial 30, [23], ⟨123, true, (305203/1000000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (305203/1000000)⟩, ⟨146, true, (142469/500000)⟩, ⟨347, true, (142469/500000)⟩, ⟨69, false, (128093/200000)⟩, ⟨56, false, (78313/125000)⟩, ⟨567, true, (55477/500000)⟩, ⟨46, true, (61647/500000)⟩, ⟨157, true, (52843/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [47, 57, 74, 6, 84, 24, 72], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 6, 32, 79, 76, 57, 21], ⟨179, true, (62699/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [48, 35, 27, 80, 19, 75], ⟨79, true, (30509/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [49, 36, 28, 81, 53, 44, 70], ⟨347, false, (302981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 37, 29, 82, 52, 42], ⟨378, false, (217853/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 56, 2, 36, 33, 37, 64], ⟨457, true, (134509/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 57, 3, 37, 83, 19, 22], ⟨578, true, (47093/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [34, 59, 81, 38, 35, 1, 67], ⟨456, true, (138433/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (138433/1000000)⟩, ⟨578, true, (47093/200000)⟩, ⟨457, true, (134509/1000000)⟩, ⟨378, false, (217853/500000)⟩, ⟨347, false, (302981/500000)⟩, ⟨79, true, (30509/250000)⟩, ⟨179, true, (62699/500000)⟩, ⟨236, true, (14901/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [35, 60, 82, 39, 81, 17], ⟨689, true, (143103/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 66, 79, 80, 38, 88, 34], ⟨67, true, (3143/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 18, 76, 78, 94, 93, 39], ⟨26, true, (13437/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 19, 77, 79, 80, 21], ⟨136, true, (15809/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 64, 77, 78, 27, 88, 38], ⟨16, true, (4113/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [8, 65, 78, 79, 35, 24, 31], ⟨469, true, (34291/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [37, 69, 22, 72, 97, 96, 3], ⟨27, true, (106509/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [50, 66, 13, 70, 36, 72, 33], ⟨478, true, (34307/250000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (34307/250000)⟩, ⟨27, true, (106509/1000000)⟩, ⟨469, true, (34291/200000)⟩, ⟨16, true, (4113/25000)⟩, ⟨136, true, (15809/125000)⟩, ⟨26, true, (13437/125000)⟩, ⟨67, true, (3143/25000)⟩, ⟨689, true, (143103/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨478, true, (34307/250000)⟩, ⟨27, true, (106509/1000000)⟩, ⟨469, true, (34291/200000)⟩, ⟨16, true, (4113/25000)⟩, ⟨136, true, (15809/125000)⟩, ⟨67, true, (3143/25000)⟩, ⟨689, true, (143103/1000000)⟩, ⟨456, true, (138433/1000000)⟩, ⟨578, true, (47093/200000)⟩, ⟨457, true, (134509/1000000)⟩, ⟨378, false, (217853/500000)⟩, ⟨179, true, (62699/500000)⟩, ⟨236, true, (14901/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨146, true, (142469/500000)⟩, ⟨347, true, (142469/500000)⟩, ⟨157, true, (52843/500000)⟩, ⟨789, true, (30353/200000)⟩, ⟨137, true, (65031/500000)⟩, ⟨149, true, (3067/25000)⟩, ⟨59, true, (136101/1000000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52552338431/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 23, 25, 26, 30, 33, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [63, 62, 9], ⟨45, true, (320509/1000000)⟩⟩, ⟨.polynomial 33, [33, 63, 9], ⟨78, false, (54803/100000)⟩⟩, ⟨.polynomial 34, [5, 60, 41], ⟨18, true, (8763/25000)⟩⟩, ⟨.polynomial 35, [8, 61, 40], ⟨78, true, (7793/25000)⟩⟩, ⟨.polynomial 36, [16, 60, 57], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 56, [32, 58, 9], ⟨146, false, (657023/1000000)⟩⟩, ⟨.polynomial 37, [59, 55, 8], ⟨349, true, (71491/200000)⟩⟩, ⟨.polynomial 38, [11, 57, 46], ⟨138, true, (39059/125000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (39059/125000)⟩, ⟨349, true, (71491/200000)⟩, ⟨146, false, (657023/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (7793/25000)⟩, ⟨18, true, (8763/25000)⟩, ⟨78, false, (54803/100000)⟩, ⟨45, true, (320509/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [26, 55, 19], ⟨139, true, (17423/50000)⟩⟩, ⟨.polynomial 40, [59, 58, 15], ⟨389, true, (329103/1000000)⟩⟩, ⟨.polynomial 41, [53, 10, 48], ⟨148, true, (80807/250000)⟩⟩, ⟨.polynomial 42, [27, 19, 49], ⟨158, true, (434151/1000000)⟩⟩, ⟨.polynomial 43, [52, 23, 48], ⟨169, true, (155699/500000)⟩⟩, ⟨.polynomial 44, [51, 24, 30], ⟨189, true, (370163/1000000)⟩⟩, ⟨.polynomial 45, [75, 73, 34, 11, 45], ⟨15, true, (2001/15625)⟩⟩, ⟨.polynomial 46, [60, 34, 59, 4, 38], ⟨489, true, (135521/1000000)⟩⟩]
def state34 : List Endpoint := [⟨489, true, (135521/1000000)⟩, ⟨15, true, (2001/15625)⟩, ⟨189, true, (370163/1000000)⟩, ⟨169, true, (155699/500000)⟩, ⟨158, true, (434151/1000000)⟩, ⟨148, true, (80807/250000)⟩, ⟨389, true, (329103/1000000)⟩, ⟨139, true, (17423/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [15, 57, 1, 60, 39], ⟨59, true, (136331/1000000)⟩⟩, ⟨.polynomial 48, [62, 58, 61, 5, 40], ⟨589, true, (40053/250000)⟩⟩, ⟨.polynomial 49, [84, 72, 82, 31, 48], ⟨13, true, (85393/500000)⟩⟩, ⟨.polynomial 5, [73, 60, 10, 65, 45], ⟨149, true, (122737/1000000)⟩⟩, ⟨.polynomial 50, [81, 57, 78, 28, 18], ⟨568, true, (157729/1000000)⟩⟩, ⟨.polynomial 57, [79, 38, 78, 58, 19], ⟨689, true, (5741/40000)⟩⟩, ⟨.polynomial 51, [37, 5, 69, 21, 15, 84, 56], ⟨479, true, (58127/500000)⟩⟩, ⟨.polynomial 52, [61, 88, 71, 8, 15, 85, 55], ⟨137, true, (130149/1000000)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (130149/1000000)⟩, ⟨479, true, (58127/500000)⟩, ⟨689, true, (5741/40000)⟩, ⟨568, true, (157729/1000000)⟩, ⟨149, true, (122737/1000000)⟩, ⟨13, true, (85393/500000)⟩, ⟨589, true, (40053/250000)⟩, ⟨59, true, (136331/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 10, [72, 7, 14, 86, 71, 85, 58], ⟨789, true, (151951/1000000)⟩⟩, ⟨.polynomial 60, [39, 72, 65, 18, 68, 74, 49], ⟨467, true, (49559/500000)⟩⟩, ⟨.polynomial 53, [23, 47, 12, 88, 85, 34, 57], ⟨157, true, (13243/125000)⟩⟩, ⟨.polynomial 16, [88, 63, 9, 32, 10, 64, 58], ⟨567, true, (111081/1000000)⟩⟩, ⟨.polynomial 20, [60, 86, 7], ⟨56, false, (312883/500000)⟩⟩, ⟨.polynomial 58, [87, 60, 7], ⟨69, false, (63997/100000)⟩⟩, ⟨.polynomial 55, [83, 81, 4], ⟨347, true, (142559/500000)⟩⟩, ⟨.polynomial 59, [74, 5, 71], ⟨146, true, (142559/500000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (142559/500000)⟩, ⟨347, true, (142559/500000)⟩, ⟨69, false, (63997/100000)⟩, ⟨56, false, (312883/500000)⟩, ⟨567, true, (111081/1000000)⟩, ⟨157, true, (13243/125000)⟩, ⟨467, true, (49559/500000)⟩, ⟨789, true, (151951/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [27], ⟨123, true, (38151/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 5, 38, 95, 92, 74, 20], ⟨179, true, (125457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [66, 42, 30, 96, 17, 91], ⟨79, true, (122121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [67, 43, 31, 97, 70, 63, 87], ⟨347, false, (302977/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 72, 1, 41, 35, 43, 80], ⟨457, true, (134731/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 73, 2, 42, 98, 16, 19], ⟨578, true, (236147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [36, 75, 96, 43, 37, 1, 83], ⟨456, true, (138689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [37, 76, 97, 44, 96, 14], ⟨689, true, (35889/250000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (35889/250000)⟩, ⟨456, true, (138689/1000000)⟩, ⟨578, true, (236147/1000000)⟩, ⟨457, true, (134731/1000000)⟩, ⟨347, false, (302977/500000)⟩, ⟨79, true, (122121/1000000)⟩, ⟨179, true, (125457/1000000)⟩, ⟨123, true, (38151/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨689, true, (35889/250000)⟩, ⟨456, true, (138689/1000000)⟩, ⟨578, true, (236147/1000000)⟩, ⟨457, true, (134731/1000000)⟩, ⟨347, false, (302977/500000)⟩, ⟨179, true, (125457/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨146, true, (142559/500000)⟩, ⟨347, true, (142559/500000)⟩, ⟨157, true, (13243/125000)⟩, ⟨467, true, (49559/500000)⟩, ⟨789, true, (151951/1000000)⟩, ⟨137, true, (130149/1000000)⟩, ⟨479, true, (58127/500000)⟩, ⟨149, true, (122737/1000000)⟩, ⟨13, true, (85393/500000)⟩, ⟨59, true, (136331/1000000)⟩, ⟨489, true, (135521/1000000)⟩, ⟨148, true, (80807/250000)⟩, ⟨349, true, (71491/200000)⟩, ⟨146, false, (657023/1000000)⟩, ⟨78, true, (7793/25000)⟩, ⟨18, true, (8763/25000)⟩, ⟨27, true, (106509/1000000)⟩, ⟨378, false, (217853/500000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10959110731/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16, 17, 20, 21, 23, 24, 29, 33, 34, 36, 37, 41, 50, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [31, 43, 55, 56, 23, 63, 21], ⟨67, true, (125723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [5, 11, 53, 54, 69, 68, 24], ⟨26, true, (107497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 12, 54, 55, 56, 14], ⟨136, true, (126487/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [27, 41, 54, 55, 18, 63, 25], ⟨16, true, (164569/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [28, 42, 55, 56, 23, 17, 21], ⟨469, true, (3437/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 46, 15, 49, 72, 71, 3], ⟨27, true, (10651/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [32, 43, 11, 47, 24, 49, 23], ⟨478, true, (137261/1000000)⟩⟩, ⟨.polynomial 32, [70, 69, 10], ⟨45, true, (320731/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (320731/1000000)⟩, ⟨478, true, (137261/1000000)⟩, ⟨27, true, (10651/100000)⟩, ⟨469, true, (3437/20000)⟩, ⟨16, true, (164569/1000000)⟩, ⟨136, true, (126487/1000000)⟩, ⟨26, true, (107497/1000000)⟩, ⟨67, true, (125723/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [42, 70, 10], ⟨78, false, (136837/250000)⟩⟩, ⟨.polynomial 34, [5, 67, 49], ⟨18, true, (350569/1000000)⟩⟩, ⟨.polynomial 35, [9, 68, 48], ⟨78, true, (311723/1000000)⟩⟩, ⟨.polynomial 37, [64, 61, 6], ⟨349, true, (7157/20000)⟩⟩, ⟨.polynomial 38, [9, 63, 52], ⟨138, true, (312487/1000000)⟩⟩, ⟨.polynomial 39, [25, 61, 18], ⟨139, true, (174303/500000)⟩⟩, ⟨.polynomial 40, [65, 64, 14], ⟨389, true, (82389/250000)⟩⟩, ⟨.polynomial 41, [59, 8, 54], ⟨148, true, (323261/1000000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (323261/1000000)⟩, ⟨389, true, (82389/250000)⟩, ⟨139, true, (174303/500000)⟩, ⟨138, true, (312487/1000000)⟩, ⟨349, true, (7157/20000)⟩, ⟨78, true, (311723/1000000)⟩, ⟨18, true, (350569/1000000)⟩, ⟨78, false, (136837/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [25, 18, 55], ⟨158, true, (435091/1000000)⟩⟩, ⟨.polynomial 43, [58, 22, 54], ⟨169, true, (311457/1000000)⟩⟩, ⟨.polynomial 44, [57, 23, 29], ⟨189, true, (46301/125000)⟩⟩, ⟨.polynomial 45, [80, 78, 35, 9, 52], ⟨15, true, (32041/250000)⟩⟩, ⟨.polynomial 1, [82, 77, 36, 9, 54], ⟨79, true, (61061/500000)⟩⟩, ⟨.polynomial 46, [67, 35, 66, 5, 48], ⟨489, true, (33887/250000)⟩⟩, ⟨.polynomial 47, [14, 64, 2, 67, 49], ⟨59, true, (34107/250000)⟩⟩, ⟨.polynomial 48, [69, 65, 68, 6, 50], ⟨589, true, (80249/500000)⟩⟩]
def state40 : List Endpoint := [⟨589, true, (80249/500000)⟩, ⟨59, true, (34107/250000)⟩, ⟨489, true, (33887/250000)⟩, ⟨79, true, (61061/500000)⟩, ⟨15, true, (32041/250000)⟩, ⟨189, true, (46301/125000)⟩, ⟨169, true, (311457/1000000)⟩, ⟨158, true, (435091/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [90, 78, 88, 30, 56], ⟨13, true, (42697/250000)⟩⟩, ⟨.polynomial 5, [79, 67, 11, 72, 55], ⟨149, true, (61379/500000)⟩⟩, ⟨.polynomial 50, [87, 64, 84, 28, 17], ⟨568, true, (158041/1000000)⟩⟩, ⟨.polynomial 57, [85, 38, 84, 65, 18], ⟨689, true, (28747/200000)⟩⟩, ⟨.polynomial 51, [36, 5, 76, 20, 16, 90, 64], ⟨479, true, (116379/1000000)⟩⟩, ⟨.polynomial 52, [68, 94, 78, 9, 16, 91, 63], ⟨137, true, (130183/1000000)⟩⟩, ⟨.polynomial 10, [79, 7, 15, 92, 78, 91, 66], ⟨789, true, (15203/100000)⟩⟩, ⟨.polynomial 60, [38, 79, 72, 19, 75, 81, 59], ⟨467, true, (19839/200000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (19839/200000)⟩, ⟨789, true, (15203/100000)⟩, ⟨137, true, (130183/1000000)⟩, ⟨479, true, (116379/1000000)⟩, ⟨689, true, (28747/200000)⟩, ⟨568, true, (158041/1000000)⟩, ⟨149, true, (61379/500000)⟩, ⟨13, true, (42697/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨467, true, (19839/200000)⟩, ⟨789, true, (15203/100000)⟩, ⟨137, true, (130183/1000000)⟩, ⟨479, true, (116379/1000000)⟩, ⟨689, true, (28747/200000)⟩, ⟨568, true, (158041/1000000)⟩, ⟨149, true, (61379/500000)⟩, ⟨13, true, (42697/250000)⟩, ⟨589, true, (80249/500000)⟩, ⟨59, true, (34107/250000)⟩, ⟨489, true, (33887/250000)⟩, ⟨79, true, (61061/500000)⟩, ⟨189, true, (46301/125000)⟩, ⟨169, true, (311457/1000000)⟩, ⟨148, true, (323261/1000000)⟩, ⟨349, true, (7157/20000)⟩, ⟨78, true, (311723/1000000)⟩, ⟨18, true, (350569/1000000)⟩, ⟨78, false, (136837/250000)⟩, ⟨45, true, (320731/1000000)⟩, ⟨27, true, (10651/100000)⟩, ⟨67, true, (125723/1000000)⟩, ⟨456, true, (138689/1000000)⟩, ⟨578, true, (236147/1000000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (249451761529/500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 20, 21, 22, 23, 24, 26, 31, 33, 34, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [17, 24, 12, 60, 57, 23, 31], ⟨157, true, (1657/15625)⟩⟩, ⟨.polynomial 16, [60, 36, 9, 22, 10, 37, 32], ⟨567, true, (111133/1000000)⟩⟩, ⟨.polynomial 20, [34, 58, 7], ⟨56, false, (312727/500000)⟩⟩, ⟨.polynomial 61, [24, 14, 38], ⟨69, true, (68169/200000)⟩⟩, ⟨.polynomial 58, [60, 35, 8], ⟨69, false, (7997/12500)⟩⟩, ⟨.polynomial 55, [56, 55, 5], ⟨347, true, (57039/200000)⟩⟩, ⟨.polynomial 59, [48, 6, 45], ⟨146, true, (57039/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 5, 28, 67, 64, 47, 20], ⟨179, true, (62741/500000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (62741/500000)⟩, ⟨146, true, (57039/200000)⟩, ⟨347, true, (57039/200000)⟩, ⟨69, false, (7997/12500)⟩, ⟨69, true, (68169/200000)⟩, ⟨56, false, (312727/500000)⟩, ⟨567, true, (111133/1000000)⟩, ⟨157, true, (1657/15625)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [40, 31, 24, 68, 17, 63], ⟨79, true, (30539/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [41, 32, 25, 69, 42, 37], ⟨378, false, (87141/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [5, 45, 1, 31, 29, 32, 53], ⟨457, true, (33707/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 46, 2, 32, 70, 16, 19], ⟨578, true, (118217/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [30, 48, 68, 33, 31, 1, 56], ⟨456, true, (347/2500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 49, 69, 34, 68, 14], ⟨689, true, (143749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [45, 0, 10, 70, 46, 23], ⟨56, false, (62527/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 56, 68, 69, 35, 76, 31], ⟨67, true, (31431/250000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (31431/250000)⟩, ⟨56, false, (62527/100000)⟩, ⟨689, true, (143749/1000000)⟩, ⟨456, true, (347/2500)⟩, ⟨578, true, (118217/500000)⟩, ⟨457, true, (33707/250000)⟩, ⟨378, false, (87141/200000)⟩, ⟨79, true, (30539/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [6, 52, 65, 66, 23, 74, 33], ⟨16, true, (164581/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [7, 53, 66, 67, 32, 20, 27], ⟨469, true, (172011/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [43, 53, 10, 57, 32, 59, 28], ⟨478, true, (137271/1000000)⟩⟩, ⟨.polynomial 32, [80, 79, 8], ⟨45, true, (80207/250000)⟩⟩, ⟨.polynomial 33, [52, 80, 8], ⟨78, false, (547061/1000000)⟩⟩, ⟨.polynomial 34, [4, 77, 59], ⟨18, true, (350581/1000000)⟩⟩, ⟨.polynomial 35, [6, 78, 58], ⟨78, true, (77931/250000)⟩⟩, ⟨.polynomial 37, [74, 71, 5], ⟨349, true, (358011/1000000)⟩⟩]
def state44 : List Endpoint := [⟨349, true, (358011/1000000)⟩, ⟨78, true, (77931/250000)⟩, ⟨18, true, (350581/1000000)⟩, ⟨78, false, (547061/1000000)⟩, ⟨45, true, (80207/250000)⟩, ⟨478, true, (137271/1000000)⟩, ⟨469, true, (172011/1000000)⟩, ⟨16, true, (164581/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [26, 70, 16], ⟨139, true, (69733/200000)⟩⟩, ⟨.polynomial 40, [74, 73, 11], ⟨389, true, (329749/1000000)⟩⟩, ⟨.polynomial 41, [68, 7, 63], ⟨148, true, (323271/1000000)⟩⟩, ⟨.polynomial 42, [26, 15, 64], ⟨158, true, (217741/500000)⟩⟩, ⟨.polynomial 43, [67, 20, 63], ⟨169, true, (155741/500000)⟩⟩, ⟨.polynomial 44, [66, 21, 30], ⟨189, true, (23157/62500)⟩⟩, ⟨.polynomial 45, [89, 87, 39, 8, 61], ⟨15, true, (25641/200000)⟩⟩, ⟨.polynomial 46, [75, 37, 74, 4, 57], ⟨489, true, (135557/1000000)⟩⟩]
def state45 : List Endpoint := [⟨489, true, (135557/1000000)⟩, ⟨15, true, (25641/200000)⟩, ⟨189, true, (23157/62500)⟩, ⟨169, true, (155741/500000)⟩, ⟨158, true, (217741/500000)⟩, ⟨148, true, (323271/1000000)⟩, ⟨389, true, (329749/1000000)⟩, ⟨139, true, (69733/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨489, true, (135557/1000000)⟩, ⟨15, true, (25641/200000)⟩, ⟨189, true, (23157/62500)⟩, ⟨169, true, (155741/500000)⟩, ⟨158, true, (217741/500000)⟩, ⟨148, true, (323271/1000000)⟩, ⟨389, true, (329749/1000000)⟩, ⟨139, true, (69733/200000)⟩, ⟨349, true, (358011/1000000)⟩, ⟨78, true, (77931/250000)⟩, ⟨18, true, (350581/1000000)⟩, ⟨78, false, (547061/1000000)⟩, ⟨45, true, (80207/250000)⟩, ⟨67, true, (31431/250000)⟩, ⟨56, false, (62527/100000)⟩, ⟨456, true, (347/2500)⟩, ⟨578, true, (118217/500000)⟩, ⟨378, false, (87141/200000)⟩, ⟨146, true, (57039/200000)⟩, ⟨347, true, (57039/200000)⟩, ⟨789, true, (15203/100000)⟩, ⟨13, true, (42697/250000)⟩, ⟨579, true, (52117/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 20, 22, 25, 26, 33, 39, 56, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 47, [12, 35, 1, 38, 24], ⟨59, true, (13647/100000)⟩⟩, ⟨.polynomial 48, [40, 36, 39, 5, 25], ⟨589, true, (160617/1000000)⟩⟩, ⟨.polynomial 5, [49, 37, 9, 42, 28], ⟨149, true, (61383/500000)⟩⟩, ⟨.polynomial 50, [56, 34, 53, 19, 14], ⟨568, true, (158173/1000000)⟩⟩, ⟨.polynomial 57, [54, 24, 53, 35, 15], ⟨689, true, (8989/62500)⟩⟩, ⟨.polynomial 51, [24, 4, 46, 17, 13, 59, 34], ⟨479, true, (7277/62500)⟩⟩, ⟨.polynomial 10, [48, 5, 12, 60, 47, 59, 35], ⟨789, true, (2376/15625)⟩⟩, ⟨.polynomial 60, [25, 48, 41, 15, 44, 50, 32], ⟨467, true, (99227/1000000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (99227/1000000)⟩, ⟨789, true, (2376/15625)⟩, ⟨479, true, (7277/62500)⟩, ⟨689, true, (8989/62500)⟩, ⟨568, true, (158173/1000000)⟩, ⟨149, true, (61383/500000)⟩, ⟨589, true, (160617/1000000)⟩, ⟨59, true, (13647/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 53, [18, 30, 10, 62, 59, 24, 35], ⟨157, true, (106091/1000000)⟩⟩, ⟨.polynomial 16, [62, 39, 7, 22, 8, 40, 36], ⟨567, true, (22231/200000)⟩⟩, ⟨.polynomial 58, [60, 37, 5], ⟨69, false, (639671/1000000)⟩⟩, ⟨.polynomial 55, [57, 56, 3], ⟨347, true, (285227/1000000)⟩⟩, ⟨.polynomial 59, [49, 4, 46], ⟨146, true, (285227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 3, 26, 67, 64, 48, 16], ⟨179, true, (15687/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [42, 30, 23, 68, 13, 63], ⟨79, true, (122171/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 45, 0, 28, 27, 30, 53], ⟨457, true, (13487/100000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (13487/100000)⟩, ⟨79, true, (122171/1000000)⟩, ⟨179, true, (15687/125000)⟩, ⟨146, true, (285227/1000000)⟩, ⟨347, true, (285227/1000000)⟩, ⟨69, false, (639671/1000000)⟩, ⟨567, true, (22231/200000)⟩, ⟨157, true, (106091/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 46, 1, 29, 69, 12, 14], ⟨578, true, (47311/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [28, 48, 67, 30, 29, 1, 56], ⟨456, true, (4339/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [35, 49, 62, 63, 39, 70, 28], ⟨16, true, (164583/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [36, 50, 63, 64, 27, 13, 19], ⟨469, true, (86039/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [43, 50, 6, 54, 25, 56, 20], ⟨478, true, (68637/500000)⟩⟩, ⟨.polynomial 32, [76, 75, 5], ⟨45, true, (32087/100000)⟩⟩, ⟨.polynomial 33, [50, 76, 5], ⟨78, false, (27347/50000)⟩⟩, ⟨.polynomial 34, [4, 73, 56], ⟨18, true, (350583/1000000)⟩⟩]
def state48 : List Endpoint := [⟨18, true, (350583/1000000)⟩, ⟨78, false, (27347/50000)⟩, ⟨45, true, (32087/100000)⟩, ⟨478, true, (68637/500000)⟩, ⟨469, true, (86039/500000)⟩, ⟨16, true, (164583/1000000)⟩, ⟨456, true, (4339/31250)⟩, ⟨578, true, (47311/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨18, true, (350583/1000000)⟩, ⟨78, false, (27347/50000)⟩, ⟨45, true, (32087/100000)⟩, ⟨478, true, (68637/500000)⟩, ⟨469, true, (86039/500000)⟩, ⟨456, true, (4339/31250)⟩, ⟨578, true, (47311/200000)⟩, ⟨146, true, (285227/1000000)⟩, ⟨347, true, (285227/1000000)⟩, ⟨157, true, (106091/1000000)⟩, ⟨789, true, (2376/15625)⟩, ⟨149, true, (61383/500000)⟩, ⟨59, true, (13647/100000)⟩, ⟨78, true, (77931/250000)⟩, ⟨67, true, (31431/250000)⟩, ⟨378, false, (87141/200000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 6, 7, 11, 12, 15, 17, 21, 23, 33, 37, 41, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [33, 30, 4], ⟨349, true, (179039/500000)⟩⟩, ⟨.polynomial 41, [27, 4, 24], ⟨148, true, (161637/500000)⟩⟩, ⟨.polynomial 42, [11, 8, 25], ⟨158, true, (217823/500000)⟩⟩, ⟨.polynomial 45, [42, 41, 15, 3, 21], ⟨15, true, (64111/500000)⟩⟩, ⟨.polynomial 46, [32, 15, 31, 2, 20], ⟨489, true, (135561/1000000)⟩⟩, ⟨.polynomial 47, [7, 30, 1, 32, 21], ⟨59, true, (17061/125000)⟩⟩, ⟨.polynomial 48, [34, 31, 33, 3, 22], ⟨589, true, (80333/500000)⟩⟩, ⟨.polynomial 50, [46, 29, 44, 13, 8], ⟨568, true, (39557/250000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (39557/250000)⟩, ⟨589, true, (80333/500000)⟩, ⟨59, true, (17061/125000)⟩, ⟨489, true, (135561/1000000)⟩, ⟨15, true, (64111/500000)⟩, ⟨158, true, (217823/500000)⟩, ⟨148, true, (161637/500000)⟩, ⟨349, true, (179039/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [45, 18, 44, 30, 9], ⟨689, true, (71931/500000)⟩⟩, ⟨.polynomial 51, [17, 3, 38, 11, 8, 49, 29], ⟨479, true, (23291/200000)⟩⟩, ⟨.polynomial 60, [17, 39, 34, 9, 36, 40, 27], ⟨467, true, (99241/1000000)⟩⟩, ⟨.polynomial 58, [48, 29, 2], ⟨69, false, (639633/1000000)⟩⟩, ⟨.polynomial 59, [38, 1, 36], ⟨146, true, (285241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [32, 19, 26, 53, 7, 49], ⟨79, true, (61089/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 35, 0, 28, 16, 19, 41], ⟨457, true, (16861/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 36, 1, 29, 54, 7, 8], ⟨578, true, (118303/500000)⟩⟩]
def state50 : List Endpoint := [⟨578, true, (118303/500000)⟩, ⟨457, true, (16861/125000)⟩, ⟨79, true, (61089/500000)⟩, ⟨146, true, (285241/1000000)⟩, ⟨69, false, (639633/1000000)⟩, ⟨467, true, (99241/1000000)⟩, ⟨479, true, (23291/200000)⟩, ⟨689, true, (71931/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [31, 38, 47, 48, 15, 6, 11], ⟨469, true, (86053/500000)⟩⟩, ⟨.polynomial 32, [58, 57, 2], ⟨45, true, (40111/125000)⟩⟩, ⟨.polynomial 37, [51, 48, 1], ⟨349, true, (179053/500000)⟩⟩, ⟨.polynomial 45, [58, 57, 13, 19, 37], ⟨15, true, (128229/1000000)⟩⟩, ⟨.polynomial 47, [2, 45, 0, 47, 36], ⟨59, true, (8531/62500)⟩⟩, ⟨.polynomial 60, [8, 50, 45, 2, 47, 51, 38], ⟨467, true, (49623/500000)⟩⟩, ⟨.polynomial 59, [48, 0, 46], ⟨146, true, (142623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [42, 7, 36, 63, 2, 59], ⟨79, true, (122181/1000000)⟩⟩]
def state51 : List Endpoint := [⟨79, true, (122181/1000000)⟩, ⟨146, true, (142623/500000)⟩, ⟨467, true, (49623/500000)⟩, ⟨59, true, (8531/62500)⟩, ⟨15, true, (128229/1000000)⟩, ⟨349, true, (179053/500000)⟩, ⟨45, true, (40111/125000)⟩, ⟨469, true, (86053/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-350583/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-142623/500000),[])]
def factor4 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-77931/250000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-122181/1000000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[2]),(-1,[4])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor13 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (350583/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((350583/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨146, true, (142623/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((142623/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (77931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((77931/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (122181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((122181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(65739/125000)), ((31/251),(470329/1000000)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((85643/200000),(218783/250000)), ((39721/200000),(591249/1000000)), ((147621/1000000),(115639/200000)), ((435229/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(232507/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(65739/125000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((133357/250000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((213761/500000),(220/251)), ((24739/125000),(591249/1000000)), ((147621/1000000),(581301/1000000)), ((435229/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(116643/250000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(116643/250000)⟩, ⟨1,0,false,(65739/125000)⟩, ⟨2,3,true,(133357/250000)⟩, ⟨3,7,false,(591249/1000000)⟩, ⟨4,7,true,(24739/125000)⟩, ⟨5,6,true,(213761/500000)⟩, ⟨6,9,true,(435229/1000000)⟩, ⟨7,8,true,(147621/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(65739/125000)), ((31/251),(470329/1000000)), ((133357/250000),(220/251)), ((267189/500000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((213761/500000),(875621/1000000)), ((24739/125000),(591249/1000000)), ((147621/1000000),(144949/250000)), ((435229/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(232811/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,5,true,(133357/250000)⟩, ⟨9,2,true,(531951/1000000)⟩, ⟨10,4,true,(133357/250000)⟩, ⟨11,8,false,(144949/250000)⟩, ⟨12,2,true,(133357/250000)⟩, ⟨0,11,false,(232811/500000)⟩, ⟨13,3,true,(267189/500000)⟩, ⟨14,6,false,(875621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(65739/125000)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((267493/500000),(220/251)), ((267189/500000),(220/251)), ((267189/500000),(220/251)), ((213983/500000),(875621/1000000)), ((49589/250000),(591249/1000000)), ((147621/1000000),(289411/500000)), ((435229/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(232507/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨4,7,true,(49589/250000)⟩, ⟨5,6,true,(213983/500000)⟩, ⟨8,5,true,(267189/500000)⟩, ⟨10,4,true,(267189/500000)⟩, ⟨11,8,false,(289411/500000)⟩, ⟨12,2,true,(267189/500000)⟩, ⟨0,11,false,(232507/500000)⟩, ⟨13,3,true,(267493/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨14,6,false,(218783/250000)⟩, ⟨4,7,true,(39721/200000)⟩, ⟨5,6,true,(85643/200000)⟩, ⟨8,5,true,(267493/500000)⟩, ⟨10,4,true,(267493/500000)⟩, ⟨11,8,false,(115639/200000)⟩, ⟨12,2,true,(267493/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact coordinate_bounds p hbox hs hstate51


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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmm
