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

/-! The scalar contradiction of the CR/SH route BoundsRppmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppm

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

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,4) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht3 (by rfl)
  let tb16 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht11 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (3,5,7) true) :=
    Plucker.infer_sound (p := ⟨3,0,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨3,0,5,7,9⟩ tb19 = some (Bracket.fact (3,5,7) true))
  let tb20 := (Bracket.fact (3,5,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 50, 66, 52, 19], ⟨123, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [51, 42, 50, 45, 9], ⟨136, true, (4369/40000)⟩⟩, ⟨.polynomial 2, [71, 52, 64, 1, 13], ⟨13, true, (53977/500000)⟩⟩, ⟨.polynomial 3, [0, 36, 65, 48, 12], ⟨18, true, (30793/250000)⟩⟩, ⟨.polynomial 4, [54, 33, 48, 41, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [55, 28, 50, 39, 8], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [56, 61, 39, 71, 53, 65, 11], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 7, [66, 54, 62, 57, 3, 56, 26], ⟨168, true, (100849/1000000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (100849/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨18, true, (30793/250000)⟩, ⟨13, true, (53977/500000)⟩, ⟨136, true, (4369/40000)⟩, ⟨123, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 46, 31, 54, 41, 47, 12], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 9, [49, 4, 47, 43, 48, 42, 18], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 10, [59, 31, 51, 43, 56, 2, 15], ⟨469, true, (57993/500000)⟩⟩, ⟨.polynomial 11, [62, 66, 74, 53, 78, 43, 30], ⟨568, true, (50743/500000)⟩⟩, ⟨.polynomial 12, [62, 67, 74, 54, 9, 44, 31], ⟨168, true, (29943/250000)⟩⟩, ⟨.polynomial 13, [81, 36, 75, 53, 10, 4, 22], ⟨78, true, (68693/500000)⟩⟩, ⟨.polynomial 14, [65, 36, 51, 53, 64, 40, 21], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 15, [80, 8, 64], ⟨34, true, (164839/500000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (164839/500000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (68693/500000)⟩, ⟨168, true, (29943/250000)⟩, ⟨568, true, (50743/500000)⟩, ⟨469, true, (57993/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨478, true, (112813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 69, 1], ⟨49, true, (57169/200000)⟩⟩, ⟨.polynomial 17, [77, 3, 44], ⟨58, true, (161693/500000)⟩⟩, ⟨.polynomial 18, [4, 71, 8], ⟨89, true, (65109/200000)⟩⟩, ⟨.polynomial 19, [28, 13, 53], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 20, [69, 61, 9], ⟨349, true, (150993/500000)⟩⟩, ⟨.polynomial 21, [19, 63, 8], ⟨138, true, (321997/1000000)⟩⟩, ⟨.polynomial 22, [56, 13, 45], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 23, [85, 38], ⟨15, true, (24069/250000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (24069/250000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (321997/1000000)⟩, ⟨349, true, (150993/500000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (65109/200000)⟩, ⟨58, true, (161693/500000)⟩, ⟨49, true, (57169/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [72, 34], ⟨357, true, (9197/62500)⟩⟩, ⟨.polynomial 25, [2, 25], ⟨489, true, (97267/1000000)⟩⟩, ⟨.polynomial 26, [78], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 27, [77], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, false⟩, [45, 70, 83, 93, 46, 41], ⟨56, false, (732259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [46, 71, 84, 94, 45, 41], ⟨69, false, (11346/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [47, 72, 85, 95, 93, 81, 66], ⟨456, true, (32157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 73, 86, 96, 92, 79, 22], ⟨467, true, (31717/250000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (31717/250000)⟩, ⟨456, true, (32157/250000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (97267/1000000)⟩, ⟨357, true, (9197/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [49, 74, 87, 97, 15, 11, 6], ⟨469, true, (161987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [50, 75, 88, 98, 91, 27, 56], ⟨167, true, (97471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [51, 76, 89, 99, 15, 72], ⟨689, true, (99483/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [49, 69, 93, 96, 90, 67, 22], ⟨678, true, (48153/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 64, 92, 96, 93, 65, 60], ⟨179, true, (58311/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 57, 90, 93, 100, 6, 72], ⟨457, true, (15173/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 58, 91, 94, 20, 26, 63], ⟨578, true, (123593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 7, 82, 88, 36, 101, 97], ⟨16, true, (121937/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (121937/1000000)⟩, ⟨578, true, (123593/1000000)⟩, ⟨457, true, (15173/125000)⟩, ⟨179, true, (58311/500000)⟩, ⟨678, true, (48153/500000)⟩, ⟨689, true, (99483/1000000)⟩, ⟨167, true, (97471/1000000)⟩, ⟨469, true, (161987/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (121937/1000000)⟩, ⟨578, true, (123593/1000000)⟩, ⟨457, true, (15173/125000)⟩, ⟨179, true, (58311/500000)⟩, ⟨678, true, (48153/500000)⟩, ⟨689, true, (99483/1000000)⟩, ⟨167, true, (97471/1000000)⟩, ⟨469, true, (161987/1000000)⟩, ⟨467, true, (31717/250000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (9197/62500)⟩, ⟨15, true, (24069/250000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (321997/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨34, true, (164839/500000)⟩, ⟨78, true, (68693/500000)⟩, ⟨168, true, (29943/250000)⟩, ⟨568, true, (50743/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (53977/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 24, 26, 27, 28, 30, 34, 35, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 63, 65, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81, 82, 83, 87, 89, 90, 91, 92, 94, 95, 97, 98, 100, 101, 102, 104, 105, 107, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 8, 58, 60, 61, 23], ⟨136, true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [35, 8, 57, 61, 31, 29], ⟨169, false, (588929/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 51, 25, 15, 61, 55, 17], ⟨478, true, (127553/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [32, 47, 0, 54, 38, 62], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 48, 1, 55, 65, 20], ⟨137, true, (125483/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 49, 6, 54, 78, 30, 76], ⟨37, true, (86373/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [4, 49, 9, 12, 54, 27, 51], ⟨578, true, (31013/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [33, 29, 10, 51, 7, 72, 71], ⟨67, true, (6103/50000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (6103/50000)⟩, ⟨578, true, (31013/250000)⟩, ⟨37, true, (86373/500000)⟩, ⟨137, true, (125483/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (127553/1000000)⟩, ⟨169, false, (588929/1000000)⟩, ⟨136, true, (114149/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [49, 2, 76], ⟨357, false, (610749/1000000)⟩⟩, ⟨.polynomial 29, [78, 77, 11], ⟨45, true, (38423/125000)⟩⟩, ⟨.polynomial 30, [78, 29, 3], ⟨58, true, (177219/500000)⟩⟩, ⟨.polynomial 31, [71, 69, 19], ⟨347, true, (78217/250000)⟩⟩, ⟨.polynomial 32, [72, 68, 19], ⟨349, true, (347987/1000000)⟩⟩, ⟨.polynomial 33, [12, 70, 33], ⟨138, true, (326921/1000000)⟩⟩, ⟨.polynomial 34, [9, 69, 17], ⟨139, true, (67021/200000)⟩⟩, ⟨.polynomial 35, [73, 72, 19], ⟨378, true, (141153/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (141153/500000)⟩, ⟨139, true, (67021/200000)⟩, ⟨138, true, (326921/1000000)⟩, ⟨349, true, (347987/1000000)⟩, ⟨347, true, (78217/250000)⟩, ⟨58, true, (177219/500000)⟩, ⟨45, true, (38423/125000)⟩, ⟨357, false, (610749/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [73, 72, 21], ⟨389, true, (285483/1000000)⟩⟩, ⟨.polynomial 37, [68, 14, 61], ⟨148, true, (313553/1000000)⟩⟩, ⟨.polynomial 38, [67, 11, 62], ⟨158, true, (77513/250000)⟩⟩, ⟨.polynomial 39, [25, 22, 62], ⟨169, true, (307093/1000000)⟩⟩, ⟨.polynomial 40, [64, 23, 42], ⟨189, true, (304781/1000000)⟩⟩, ⟨.polynomial 41, [82, 79, 81, 16, 17], ⟨136, true, (1469/12500)⟩⟩, ⟨.polynomial 42, [75, 46, 74, 4, 33], ⟨489, true, (129623/1000000)⟩⟩, ⟨.polynomial 43, [13, 70, 37, 75, 34], ⟨59, true, (3067/25000)⟩⟩]
def state7 : List Endpoint := [⟨59, true, (3067/25000)⟩, ⟨489, true, (129623/1000000)⟩, ⟨136, true, (1469/12500)⟩, ⟨189, true, (304781/1000000)⟩, ⟨169, true, (307093/1000000)⟩, ⟨158, true, (77513/250000)⟩, ⟨148, true, (313553/1000000)⟩, ⟨389, true, (285483/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [77, 71, 76, 5, 35], ⟨589, true, (1914/15625)⟩⟩, ⟨.polynomial 2, [99, 86, 95, 37, 62], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 4, [87, 73, 11, 80, 59], ⟨149, true, (24171/200000)⟩⟩, ⟨.polynomial 5, [88, 71, 13, 78, 56], ⟨137, true, (126091/1000000)⟩⟩, ⟨.polynomial 45, [16, 4, 83, 18, 15, 96, 69], ⟨479, true, (7083/62500)⟩⟩, ⟨.polynomial 46, [13, 5, 12, 97, 84, 18, 70], ⟨789, true, (107411/1000000)⟩⟩, ⟨.polynomial 6, [91, 95, 12, 102, 89, 30, 61], ⟨46, true, (30447/200000)⟩⟩, ⟨.polynomial 47, [78, 100, 4, 99, 83, 98, 42], ⟨79, true, (93259/1000000)⟩⟩]
def state8 : List Endpoint := [⟨79, true, (93259/1000000)⟩, ⟨46, true, (30447/200000)⟩, ⟨789, true, (107411/1000000)⟩, ⟨479, true, (7083/62500)⟩, ⟨137, true, (126091/1000000)⟩, ⟨149, true, (24171/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (1914/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨79, true, (93259/1000000)⟩, ⟨46, true, (30447/200000)⟩, ⟨789, true, (107411/1000000)⟩, ⟨479, true, (7083/62500)⟩, ⟨137, true, (126091/1000000)⟩, ⟨149, true, (24171/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (1914/15625)⟩, ⟨489, true, (129623/1000000)⟩, ⟨136, true, (1469/12500)⟩, ⟨189, true, (304781/1000000)⟩, ⟨169, true, (307093/1000000)⟩, ⟨148, true, (313553/1000000)⟩, ⟨389, true, (285483/1000000)⟩, ⟨378, true, (141153/500000)⟩, ⟨349, true, (347987/1000000)⟩, ⟨347, true, (78217/250000)⟩, ⟨45, true, (38423/125000)⟩, ⟨357, false, (610749/1000000)⟩, ⟨67, true, (6103/50000)⟩, ⟨578, true, (31013/250000)⟩, ⟨37, true, (86373/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨34, true, (164839/500000)⟩, ⟨168, true, (29943/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 28, 41, 42, 43, 46, 50, 52, 58, 59, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [28, 15, 10, 58, 11, 57, 36], ⟨689, true, (56237/500000)⟩⟩, ⟨.polynomial 8, [50, 14, 45, 16, 13, 54, 33], ⟨478, true, (63821/500000)⟩⟩, ⟨.polynomial 12, [61, 64, 69, 57, 8, 50, 44], ⟨168, true, (12581/100000)⟩⟩, ⟨.polynomial 13, [30, 47, 70, 17, 9, 1, 39], ⟨78, true, (74249/500000)⟩⟩, ⟨.polynomial 15, [73, 5, 62], ⟨34, true, (67647/200000)⟩⟩, ⟨.polynomial 16, [71, 5, 8], ⟨49, true, (299587/1000000)⟩⟩, ⟨.polynomial 17, [71, 2, 26], ⟨58, true, (7311/20000)⟩⟩, ⟨.polynomial 49, [26, 7, 50], ⟨69, true, (308319/1000000)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (308319/1000000)⟩, ⟨58, true, (7311/20000)⟩, ⟨49, true, (299587/1000000)⟩, ⟨34, true, (67647/200000)⟩, ⟨78, true, (74249/500000)⟩, ⟨168, true, (12581/100000)⟩, ⟨478, true, (63821/500000)⟩, ⟨689, true, (56237/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [17, 63, 5], ⟨138, true, (33633/100000)⟩⟩, ⟨.polynomial 50, [64, 63, 8], ⟨389, true, (149237/500000)⟩⟩, ⟨.polynomial 22, [59, 8, 54], ⟨148, true, (156821/500000)⟩⟩, ⟨.polynomial 51, [25, 29], ⟨358, true, (28441/250000)⟩⟩, ⟨.polynomial 24, [28, 49], ⟨357, true, (82507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [54, 0, 78, 34, 53, 47], ⟨378, false, (489699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [54, 69, 76, 83, 31, 74, 65], ⟨456, true, (66649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 70, 77, 84, 81, 31, 13], ⟨467, true, (134881/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (134881/1000000)⟩, ⟨456, true, (66649/500000)⟩, ⟨378, false, (489699/1000000)⟩, ⟨357, true, (82507/500000)⟩, ⟨358, true, (28441/250000)⟩, ⟨148, true, (156821/500000)⟩, ⟨389, true, (149237/500000)⟩, ⟨138, true, (33633/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [56, 71, 78, 85, 10, 31, 24], ⟨469, true, (7741/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 72, 79, 86, 81, 21, 61], ⟨167, true, (19689/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [57, 71, 18, 39, 11, 6, 25], ⟨578, true, (143459/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [57, 68, 83, 85, 81, 67, 16], ⟨678, true, (24263/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [44, 65, 39, 85, 83, 66, 31], ⟨179, true, (12019/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 64, 21, 40, 38, 6, 71], ⟨457, true, (1963/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 6, 78, 80, 28, 89, 86], ⟨16, true, (134117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [45, 7, 79, 81, 82, 27], ⟨136, true, (117607/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (117607/1000000)⟩, ⟨16, true, (134117/1000000)⟩, ⟨457, true, (1963/15625)⟩, ⟨179, true, (12019/100000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (143459/1000000)⟩, ⟨167, true, (19689/200000)⟩, ⟨469, true, (7741/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 71, 28, 11, 81, 75, 13], ⟨478, true, (134539/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [56, 69, 0, 74, 84, 16], ⟨137, true, (127253/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 70, 7, 73, 96, 32, 94], ⟨37, true, (21499/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [56, 29, 6, 71, 4, 89, 19], ⟨67, true, (128421/1000000)⟩⟩, ⟨.polynomial 28, [69, 1, 93], ⟨357, false, (113701/200000)⟩⟩, ⟨.polynomial 29, [95, 94, 7], ⟨45, true, (19477/62500)⟩⟩, ⟨.polynomial 30, [95, 26, 11], ⟨58, true, (384957/1000000)⟩⟩, ⟨.polynomial 31, [89, 87, 15], ⟨347, true, (320881/1000000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (320881/1000000)⟩, ⟨58, true, (384957/1000000)⟩, ⟨45, true, (19477/62500)⟩, ⟨357, false, (113701/200000)⟩, ⟨67, true, (128421/1000000)⟩, ⟨37, true, (21499/100000)⟩, ⟨137, true, (127253/1000000)⟩, ⟨478, true, (134539/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨347, true, (320881/1000000)⟩, ⟨58, true, (384957/1000000)⟩, ⟨45, true, (19477/62500)⟩, ⟨357, false, (113701/200000)⟩, ⟨67, true, (128421/1000000)⟩, ⟨37, true, (21499/100000)⟩, ⟨137, true, (127253/1000000)⟩, ⟨478, true, (134539/1000000)⟩, ⟨136, true, (117607/1000000)⟩, ⟨16, true, (134117/1000000)⟩, ⟨179, true, (12019/100000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (143459/1000000)⟩, ⟨167, true, (19689/200000)⟩, ⟨469, true, (7741/40000)⟩, ⟨378, false, (489699/1000000)⟩, ⟨389, true, (149237/500000)⟩, ⟨34, true, (67647/200000)⟩, ⟨168, true, (12581/100000)⟩, ⟨789, true, (107411/1000000)⟩, ⟨149, true, (24171/200000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 22, 27, 29, 34, 37, 38, 54, 55, 56, 57, 58, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [52, 48, 14], ⟨349, true, (15181/40000)⟩⟩, ⟨.polynomial 33, [9, 50, 19], ⟨138, true, (336417/1000000)⟩⟩, ⟨.polynomial 34, [8, 49, 12], ⟨139, true, (340443/1000000)⟩⟩, ⟨.polynomial 35, [53, 52, 14], ⟨378, true, (70763/250000)⟩⟩, ⟨.polynomial 37, [47, 11, 43], ⟨148, true, (320539/1000000)⟩⟩, ⟨.polynomial 38, [47, 17, 44], ⟨158, true, (329459/1000000)⟩⟩, ⟨.polynomial 39, [19, 16, 44], ⟨169, true, (62327/200000)⟩⟩, ⟨.polynomial 40, [46, 17, 26], ⟨189, true, (320601/1000000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (320601/1000000)⟩, ⟨169, true, (62327/200000)⟩, ⟨158, true, (329459/1000000)⟩, ⟨148, true, (320539/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨139, true, (340443/1000000)⟩, ⟨138, true, (336417/1000000)⟩, ⟨349, true, (15181/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 52, [13, 57, 70, 58, 23], ⟨36, true, (46907/500000)⟩⟩, ⟨.polynomial 41, [62, 59, 61, 15, 31], ⟨136, true, (58887/500000)⟩⟩, ⟨.polynomial 42, [55, 30, 54, 5, 35], ⟨489, true, (134149/1000000)⟩⟩, ⟨.polynomial 43, [13, 52, 37, 55, 36], ⟨59, true, (30993/250000)⟩⟩, ⟨.polynomial 44, [57, 53, 56, 6, 37], ⟨589, true, (64197/500000)⟩⟩, ⟨.polynomial 4, [66, 54, 10, 59, 45], ⟨149, true, (15201/125000)⟩⟩, ⟨.polynomial 5, [67, 53, 12, 57, 42], ⟨137, true, (3977/31250)⟩⟩, ⟨.polynomial 45, [15, 3, 62, 17, 14, 74, 52], ⟨479, true, (371/3125)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (371/3125)⟩, ⟨137, true, (3977/31250)⟩, ⟨149, true, (15201/125000)⟩, ⟨589, true, (64197/500000)⟩, ⟨59, true, (30993/250000)⟩, ⟨489, true, (134149/1000000)⟩, ⟨136, true, (58887/500000)⟩, ⟨36, true, (46907/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [12, 4, 32, 75, 63, 17, 53], ⟨789, true, (2251/20000)⟩⟩, ⟨.polynomial 6, [70, 73, 12, 8, 68, 26, 47], ⟨46, true, (38799/250000)⟩⟩, ⟨.polynomial 47, [59, 78, 4, 77, 62, 76, 43], ⟨79, true, (5843/62500)⟩⟩, ⟨.polynomial 48, [37, 18, 11, 71, 12, 70, 52], ⟨689, true, (121559/1000000)⟩⟩, ⟨.polynomial 8, [63, 36, 59, 19, 15, 67, 49], ⟨478, true, (26917/200000)⟩⟩, ⟨.polynomial 13, [38, 60, 82, 17, 42, 0, 54], ⟨78, true, (150931/1000000)⟩⟩, ⟨.polynomial 53, [13, 78, 71], ⟨38, true, (139907/500000)⟩⟩, ⟨.polynomial 54, [28, 4, 70], ⟨39, true, (200739/500000)⟩⟩]
def state15 : List Endpoint := [⟨39, true, (200739/500000)⟩, ⟨38, true, (139907/500000)⟩, ⟨78, true, (150931/1000000)⟩, ⟨478, true, (26917/200000)⟩, ⟨689, true, (121559/1000000)⟩, ⟨79, true, (5843/62500)⟩, ⟨46, true, (38799/250000)⟩, ⟨789, true, (2251/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [84, 5, 8], ⟨49, true, (38151/125000)⟩⟩, ⟨.polynomial 17, [84, 3, 37], ⟨58, true, (38739/100000)⟩⟩, ⟨.polynomial 49, [30, 7, 64], ⟨69, true, (314909/1000000)⟩⟩, ⟨.polynomial 21, [17, 76, 45], ⟨138, true, (42073/125000)⟩⟩, ⟨.polynomial 50, [77, 76, 8], ⟨389, true, (307559/1000000)⟩⟩, ⟨.polynomial 22, [72, 8, 68], ⟨148, true, (64117/200000)⟩⟩, ⟨.polynomial 51, [26, 33], ⟨358, true, (125753/1000000)⟩⟩, ⟨.polynomial 24, [31, 65], ⟨357, true, (169241/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (169241/1000000)⟩, ⟨358, true, (125753/1000000)⟩, ⟨148, true, (64117/200000)⟩, ⟨389, true, (307559/1000000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (314909/1000000)⟩, ⟨58, true, (38739/100000)⟩, ⟨49, true, (38151/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [69, 0, 91, 37, 68, 63], ⟨378, false, (485913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [69, 82, 89, 24, 35, 87, 78], ⟨456, true, (133997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 83, 90, 25, 94, 34, 13], ⟨467, true, (68701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [71, 84, 91, 26, 10, 34, 24], ⟨469, true, (202677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 85, 92, 27, 94, 21, 75], ⟨167, true, (49319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 84, 18, 42, 11, 6, 24], ⟨578, true, (155419/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [62, 78, 42, 97, 95, 79, 31], ⟨179, true, (120767/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 77, 20, 43, 41, 5, 83], ⟨457, true, (126279/1000000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (126279/1000000)⟩, ⟨179, true, (120767/1000000)⟩, ⟨578, true, (155419/1000000)⟩, ⟨167, true, (49319/500000)⟩, ⟨469, true, (202677/1000000)⟩, ⟨467, true, (68701/500000)⟩, ⟨456, true, (133997/1000000)⟩, ⟨378, false, (485913/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨457, true, (126279/1000000)⟩, ⟨179, true, (120767/1000000)⟩, ⟨578, true, (155419/1000000)⟩, ⟨167, true, (49319/500000)⟩, ⟨469, true, (202677/1000000)⟩, ⟨467, true, (68701/500000)⟩, ⟨378, false, (485913/1000000)⟩, ⟨357, true, (169241/1000000)⟩, ⟨148, true, (64117/200000)⟩, ⟨389, true, (307559/1000000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (314909/1000000)⟩, ⟨39, true, (200739/500000)⟩, ⟨38, true, (139907/500000)⟩, ⟨78, true, (150931/1000000)⟩, ⟨46, true, (38799/250000)⟩, ⟨789, true, (2251/20000)⟩, ⟨137, true, (3977/31250)⟩, ⟨149, true, (15201/125000)⟩, ⟨378, true, (70763/250000)⟩, ⟨37, true, (21499/100000)⟩, ⟨678, true, (24263/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 16, 17, 18, 22, 23, 25, 26, 36, 45, 51, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 5, 52, 54, 23, 63, 60], ⟨16, true, (134387/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 45, 18, 8, 54, 48, 9], ⟨478, true, (8559/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [8, 23, 53, 54, 22, 15], ⟨36, true, (94701/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 44, 1, 48, 58, 13], ⟨137, true, (25457/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [33, 20, 5, 45, 27, 17, 16], ⟨37, true, (43041/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [34, 21, 6, 46, 4, 63, 16], ⟨67, true, (6483/50000)⟩⟩, ⟨.polynomial 55, [3, 21, 60], ⟨34, true, (342897/1000000)⟩⟩, ⟨.polynomial 28, [46, 2, 68], ⟨357, false, (56829/100000)⟩⟩]
def state18 : List Endpoint := [⟨357, false, (56829/100000)⟩, ⟨34, true, (342897/1000000)⟩, ⟨67, true, (6483/50000)⟩, ⟨37, true, (43041/200000)⟩, ⟨137, true, (25457/200000)⟩, ⟨36, true, (94701/1000000)⟩, ⟨478, true, (8559/62500)⟩, ⟨16, true, (134387/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [5, 66, 59], ⟨38, true, (280701/1000000)⟩⟩, ⟨.polynomial 29, [71, 70, 9], ⟨45, true, (312279/1000000)⟩⟩, ⟨.polynomial 30, [71, 24, 12], ⟨58, true, (7987/20000)⟩⟩, ⟨.polynomial 31, [65, 63, 16], ⟨347, true, (161701/500000)⟩⟩, ⟨.polynomial 32, [66, 62, 16], ⟨349, true, (388677/1000000)⟩⟩, ⟨.polynomial 34, [9, 62, 14], ⟨139, true, (85263/250000)⟩⟩, ⟨.polynomial 37, [59, 12, 55], ⟨148, true, (5046/15625)⟩⟩, ⟨.polynomial 38, [59, 17, 56], ⟨158, true, (341419/1000000)⟩⟩]
def state19 : List Endpoint := [⟨158, true, (341419/1000000)⟩, ⟨148, true, (5046/15625)⟩, ⟨139, true, (85263/250000)⟩, ⟨349, true, (388677/1000000)⟩, ⟨347, true, (161701/500000)⟩, ⟨58, true, (7987/20000)⟩, ⟨45, true, (312279/1000000)⟩, ⟨38, true, (280701/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 39, [19, 17, 56], ⟨169, true, (62481/200000)⟩⟩, ⟨.polynomial 40, [58, 18, 33], ⟨189, true, (326317/1000000)⟩⟩, ⟨.polynomial 52, [13, 69, 9, 70, 24], ⟨36, true, (1483/15625)⟩⟩, ⟨.polynomial 42, [66, 37, 65, 4, 46], ⟨489, true, (33777/250000)⟩⟩, ⟨.polynomial 43, [10, 63, 48, 66, 47], ⟨59, true, (15521/125000)⟩⟩, ⟨.polynomial 44, [68, 64, 67, 5, 48], ⟨589, true, (132029/1000000)⟩⟩, ⟨.polynomial 4, [77, 65, 8, 70, 56], ⟨149, true, (121693/1000000)⟩⟩, ⟨.polynomial 45, [11, 2, 72, 13, 10, 84, 62], ⟨479, true, (120189/1000000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (120189/1000000)⟩, ⟨149, true, (121693/1000000)⟩, ⟨589, true, (132029/1000000)⟩, ⟨59, true, (15521/125000)⟩, ⟨489, true, (33777/250000)⟩, ⟨36, true, (1483/15625)⟩, ⟨189, true, (326317/1000000)⟩, ⟨169, true, (62481/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [43, 3, 33, 85, 73, 13, 63], ⟨789, true, (3597/31250)⟩⟩, ⟨.polynomial 6, [80, 83, 10, 6, 78, 24, 57], ⟨46, true, (78037/500000)⟩⟩, ⟨.polynomial 47, [69, 88, 3, 87, 72, 86, 53], ⟨79, true, (46757/500000)⟩⟩, ⟨.polynomial 48, [49, 14, 9, 81, 10, 80, 62], ⟨689, true, (123561/1000000)⟩⟩, ⟨.polynomial 8, [73, 37, 69, 15, 13, 77, 59], ⟨478, true, (137367/1000000)⟩⟩, ⟨.polynomial 13, [22, 70, 92, 48, 52, 0, 64], ⟨78, true, (151941/1000000)⟩⟩, ⟨.polynomial 53, [11, 88, 81], ⟨38, true, (17557/62500)⟩⟩, ⟨.polynomial 54, [26, 4, 80], ⟨39, true, (401719/1000000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (401719/1000000)⟩, ⟨38, true, (17557/62500)⟩, ⟨78, true, (151941/1000000)⟩, ⟨478, true, (137367/1000000)⟩, ⟨689, true, (123561/1000000)⟩, ⟨79, true, (46757/500000)⟩, ⟨46, true, (78037/500000)⟩, ⟨789, true, (3597/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [94, 5, 8], ⟨49, true, (306703/1000000)⟩⟩, ⟨.polynomial 17, [94, 3, 35], ⟨58, true, (10009/25000)⟩⟩, ⟨.polynomial 49, [28, 7, 74], ⟨69, true, (158087/500000)⟩⟩, ⟨.polynomial 50, [86, 85, 7], ⟨389, true, (309561/1000000)⟩⟩, ⟨.polynomial 22, [81, 7, 77], ⟨148, true, (323367/1000000)⟩⟩, ⟨.polynomial 51, [56, 29], ⟨358, true, (31453/250000)⟩⟩, ⟨.polynomial 24, [26, 74], ⟨357, true, (17057/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [78, 0, 100, 34, 77, 72], ⟨378, false, (242947/500000)⟩⟩]
def state22 : List Endpoint := [⟨378, false, (242947/500000)⟩, ⟨357, true, (17057/100000)⟩, ⟨358, true, (31453/250000)⟩, ⟨148, true, (323367/1000000)⟩, ⟨389, true, (309561/1000000)⟩, ⟨69, true, (158087/500000)⟩, ⟨58, true, (10009/25000)⟩, ⟨49, true, (306703/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨378, false, (242947/500000)⟩, ⟨357, true, (17057/100000)⟩, ⟨358, true, (31453/250000)⟩, ⟨148, true, (323367/1000000)⟩, ⟨389, true, (309561/1000000)⟩, ⟨69, true, (158087/500000)⟩, ⟨58, true, (10009/25000)⟩, ⟨49, true, (306703/1000000)⟩, ⟨39, true, (401719/1000000)⟩, ⟨38, true, (17557/62500)⟩, ⟨78, true, (151941/1000000)⟩, ⟨478, true, (137367/1000000)⟩, ⟨79, true, (46757/500000)⟩, ⟨46, true, (78037/500000)⟩, ⟨789, true, (3597/31250)⟩, ⟨149, true, (121693/1000000)⟩, ⟨589, true, (132029/1000000)⟩, ⟨489, true, (33777/250000)⟩, ⟨36, true, (1483/15625)⟩, ⟨169, true, (62481/200000)⟩, ⟨349, true, (388677/1000000)⟩, ⟨347, true, (161701/500000)⟩, ⟨45, true, (312279/1000000)⟩, ⟨67, true, (6483/50000)⟩, ⟨37, true, (43041/200000)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 27, 28, 30, 34, 35, 36, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [43, 56, 63, 18, 22, 61, 52], ⟨456, true, (16763/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 57, 64, 19, 68, 22, 12], ⟨467, true, (27673/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [45, 58, 65, 20, 9, 22, 19], ⟨469, true, (12817/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 59, 66, 21, 68, 28, 49], ⟨167, true, (98641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [46, 58, 16, 28, 10, 6, 20], ⟨578, true, (78913/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [37, 52, 28, 71, 69, 53, 24], ⟨179, true, (24173/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [37, 51, 18, 29, 28, 5, 57], ⟨457, true, (126377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [37, 5, 64, 66, 36, 75, 72], ⟨16, true, (13449/100000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (13449/100000)⟩, ⟨457, true, (126377/1000000)⟩, ⟨179, true, (24173/200000)⟩, ⟨578, true, (78913/500000)⟩, ⟨167, true, (98641/1000000)⟩, ⟨469, true, (12817/62500)⟩, ⟨467, true, (27673/200000)⟩, ⟨456, true, (16763/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 57, 33, 9, 66, 60, 11], ⟨478, true, (13783/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [9, 36, 65, 66, 33, 18], ⟨36, true, (23739/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [45, 24, 4, 56, 39, 19, 18], ⟨37, true, (215447/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [46, 25, 5, 57, 3, 74, 16], ⟨67, true, (130001/1000000)⟩⟩, ⟨.polynomial 55, [2, 25, 71], ⟨34, true, (34403/100000)⟩⟩, ⟨.polynomial 28, [57, 2, 79], ⟨357, false, (35503/62500)⟩⟩, ⟨.polynomial 56, [4, 77, 70], ⟨38, true, (70239/250000)⟩⟩, ⟨.polynomial 29, [82, 81, 8], ⟨45, true, (312377/1000000)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (312377/1000000)⟩, ⟨38, true, (70239/250000)⟩, ⟨357, false, (35503/62500)⟩, ⟨34, true, (34403/100000)⟩, ⟨67, true, (130001/1000000)⟩, ⟨37, true, (215447/1000000)⟩, ⟨36, true, (23739/250000)⟩, ⟨478, true, (13783/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [82, 26, 11], ⟨58, true, (402767/1000000)⟩⟩, ⟨.polynomial 31, [76, 74, 15], ⟨347, true, (64873/200000)⟩⟩, ⟨.polynomial 32, [77, 73, 15], ⟨349, true, (12221/31250)⟩⟩, ⟨.polynomial 34, [44, 73, 13], ⟨139, true, (6823/20000)⟩⟩, ⟨.polynomial 37, [70, 11, 66], ⟨148, true, (32383/100000)⟩⟩, ⟨.polynomial 38, [70, 16, 67], ⟨158, true, (171913/500000)⟩⟩, ⟨.polynomial 39, [18, 16, 67], ⟨169, true, (156253/500000)⟩⟩, ⟨.polynomial 40, [69, 17, 37], ⟨189, true, (328969/1000000)⟩⟩]
def state25 : List Endpoint := [⟨189, true, (328969/1000000)⟩, ⟨169, true, (156253/500000)⟩, ⟨158, true, (171913/500000)⟩, ⟨148, true, (32383/100000)⟩, ⟨139, true, (6823/20000)⟩, ⟨349, true, (12221/31250)⟩, ⟨347, true, (64873/200000)⟩, ⟨58, true, (402767/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [13, 80, 9, 81, 24], ⟨36, true, (95011/1000000)⟩⟩, ⟨.polynomial 42, [77, 40, 76, 4, 58], ⟨489, true, (33851/250000)⟩⟩, ⟨.polynomial 43, [10, 74, 60, 77, 59], ⟨59, true, (62099/500000)⟩⟩, ⟨.polynomial 44, [79, 75, 78, 5, 60], ⟨589, true, (3319/25000)⟩⟩, ⟨.polynomial 4, [88, 76, 8, 81, 67], ⟨149, true, (121707/1000000)⟩⟩, ⟨.polynomial 45, [11, 2, 83, 13, 10, 95, 73], ⟨479, true, (120601/1000000)⟩⟩, ⟨.polynomial 46, [56, 3, 34, 96, 84, 13, 74], ⟨789, true, (115689/1000000)⟩⟩, ⟨.polynomial 6, [91, 94, 10, 6, 89, 23, 68], ⟨46, true, (4883/31250)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (4883/31250)⟩, ⟨789, true, (115689/1000000)⟩, ⟨479, true, (120601/1000000)⟩, ⟨149, true, (121707/1000000)⟩, ⟨589, true, (3319/25000)⟩, ⟨59, true, (62099/500000)⟩, ⟨489, true, (33851/250000)⟩, ⟨36, true, (95011/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨46, true, (4883/31250)⟩, ⟨789, true, (115689/1000000)⟩, ⟨479, true, (120601/1000000)⟩, ⟨149, true, (121707/1000000)⟩, ⟨589, true, (3319/25000)⟩, ⟨489, true, (33851/250000)⟩, ⟨36, true, (95011/1000000)⟩, ⟨189, true, (328969/1000000)⟩, ⟨169, true, (156253/500000)⟩, ⟨148, true, (32383/100000)⟩, ⟨349, true, (12221/31250)⟩, ⟨347, true, (64873/200000)⟩, ⟨45, true, (312377/1000000)⟩, ⟨357, false, (35503/62500)⟩, ⟨34, true, (34403/100000)⟩, ⟨67, true, (130001/1000000)⟩, ⟨37, true, (215447/1000000)⟩, ⟨578, true, (78913/500000)⟩, ⟨167, true, (98641/1000000)⟩, ⟨389, true, (309561/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 16, 18, 19, 20, 21, 27, 28, 36, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [43, 62, 3, 61, 46, 60, 28], ⟨79, true, (46759/500000)⟩⟩, ⟨.polynomial 48, [24, 11, 8, 55, 9, 54, 36], ⟨689, true, (124197/1000000)⟩⟩, ⟨.polynomial 8, [47, 21, 43, 12, 11, 51, 33], ⟨478, true, (138079/1000000)⟩⟩, ⟨.polynomial 13, [17, 44, 66, 24, 27, 0, 38], ⟨78, true, (152193/1000000)⟩⟩, ⟨.polynomial 53, [10, 62, 55], ⟨38, true, (281011/1000000)⟩⟩, ⟨.polynomial 54, [21, 4, 54], ⟨39, true, (80393/200000)⟩⟩, ⟨.polynomial 16, [68, 5, 8], ⟨49, true, (307119/1000000)⟩⟩, ⟨.polynomial 17, [68, 3, 24], ⟨58, true, (403019/1000000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (403019/1000000)⟩, ⟨49, true, (307119/1000000)⟩, ⟨39, true, (80393/200000)⟩, ⟨38, true, (281011/1000000)⟩, ⟨78, true, (152193/1000000)⟩, ⟨478, true, (138079/1000000)⟩, ⟨689, true, (124197/1000000)⟩, ⟨79, true, (46759/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [23, 7, 48], ⟨69, true, (316519/1000000)⟩⟩, ⟨.polynomial 50, [60, 59, 7], ⟨389, true, (310197/1000000)⟩⟩, ⟨.polynomial 22, [55, 7, 51], ⟨148, true, (324079/1000000)⟩⟩, ⟨.polynomial 51, [32, 24], ⟨358, true, (125879/1000000)⟩⟩, ⟨.polynomial 24, [23, 48], ⟨357, true, (85539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [52, 0, 74, 29, 51, 46], ⟨378, false, (30367/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [52, 65, 72, 20, 26, 70, 61], ⟨456, true, (3353/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 66, 73, 21, 77, 26, 12], ⟨467, true, (138651/1000000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (138651/1000000)⟩, ⟨456, true, (3353/25000)⟩, ⟨378, false, (30367/62500)⟩, ⟨357, true, (85539/500000)⟩, ⟨358, true, (125879/1000000)⟩, ⟨148, true, (324079/1000000)⟩, ⟨389, true, (310197/1000000)⟩, ⟨69, true, (316519/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [54, 67, 74, 22, 9, 26, 21], ⟨469, true, (205733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 66, 16, 33, 9, 5, 21], ⟨578, true, (158353/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [45, 60, 33, 79, 77, 61, 26], ⟨179, true, (60439/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [45, 59, 18, 34, 31, 4, 65], ⟨457, true, (15799/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [45, 4, 72, 74, 44, 83, 80], ⟨16, true, (134521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 65, 41, 8, 74, 68, 10], ⟨478, true, (138103/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [8, 44, 73, 74, 38, 17], ⟨36, true, (47513/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [53, 24, 4, 64, 47, 18, 17], ⟨37, true, (215499/1000000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (215499/1000000)⟩, ⟨36, true, (47513/500000)⟩, ⟨478, true, (138103/1000000)⟩, ⟨16, true, (134521/1000000)⟩, ⟨457, true, (15799/125000)⟩, ⟨179, true, (60439/500000)⟩, ⟨578, true, (158353/1000000)⟩, ⟨469, true, (205733/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [54, 25, 5, 65, 3, 82, 15], ⟨67, true, (16261/125000)⟩⟩, ⟨.polynomial 55, [2, 25, 79], ⟨34, true, (172141/500000)⟩⟩, ⟨.polynomial 28, [65, 2, 87], ⟨357, false, (141999/250000)⟩⟩, ⟨.polynomial 56, [4, 85, 78], ⟨38, true, (140513/500000)⟩⟩, ⟨.polynomial 29, [90, 89, 8], ⟨45, true, (39049/125000)⟩⟩, ⟨.polynomial 30, [90, 25, 11], ⟨58, true, (201773/500000)⟩⟩, ⟨.polynomial 31, [84, 82, 14], ⟨347, true, (324651/1000000)⟩⟩, ⟨.polynomial 32, [85, 81, 14], ⟨349, true, (391733/1000000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (391733/1000000)⟩, ⟨347, true, (324651/1000000)⟩, ⟨58, true, (201773/500000)⟩, ⟨45, true, (39049/125000)⟩, ⟨38, true, (140513/500000)⟩, ⟨357, false, (141999/250000)⟩, ⟨34, true, (172141/500000)⟩, ⟨67, true, (16261/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨349, true, (391733/1000000)⟩, ⟨347, true, (324651/1000000)⟩, ⟨58, true, (201773/500000)⟩, ⟨45, true, (39049/125000)⟩, ⟨38, true, (140513/500000)⟩, ⟨357, false, (141999/250000)⟩, ⟨34, true, (172141/500000)⟩, ⟨67, true, (16261/125000)⟩, ⟨37, true, (215499/1000000)⟩, ⟨478, true, (138103/1000000)⟩, ⟨16, true, (134521/1000000)⟩, ⟨179, true, (60439/500000)⟩, ⟨578, true, (158353/1000000)⟩, ⟨378, false, (30367/62500)⟩, ⟨389, true, (310197/1000000)⟩, ⟨789, true, (115689/1000000)⟩, ⟨149, true, (121707/1000000)⟩, ⟨167, true, (98641/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨69, false, (11346/15625)⟩, ⟨56, false, (732259/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24069/250000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 18, 22, 33, 35, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [18, 46, 11], ⟨139, true, (341163/1000000)⟩⟩, ⟨.polynomial 37, [43, 10, 39], ⟨148, true, (324103/1000000)⟩⟩, ⟨.polynomial 38, [43, 14, 40], ⟨158, true, (344353/1000000)⟩⟩, ⟨.polynomial 39, [20, 14, 40], ⟨169, true, (312519/1000000)⟩⟩, ⟨.polynomial 40, [42, 15, 19], ⟨189, true, (329567/1000000)⟩⟩, ⟨.polynomial 52, [13, 53, 9, 54, 18], ⟨36, true, (95039/1000000)⟩⟩, ⟨.polynomial 42, [50, 22, 49, 4, 31], ⟨489, true, (135491/1000000)⟩⟩, ⟨.polynomial 43, [10, 47, 33, 50, 32], ⟨59, true, (124203/1000000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (124203/1000000)⟩, ⟨489, true, (135491/1000000)⟩, ⟨36, true, (95039/1000000)⟩, ⟨189, true, (329567/1000000)⟩, ⟨169, true, (312519/1000000)⟩, ⟨158, true, (344353/1000000)⟩, ⟨148, true, (324103/1000000)⟩, ⟨139, true, (341163/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 44, [52, 48, 51, 5, 33], ⟨589, true, (132921/1000000)⟩⟩, ⟨.polynomial 4, [61, 49, 8, 54, 40], ⟨149, true, (121709/1000000)⟩⟩, ⟨.polynomial 45, [11, 2, 56, 13, 10, 68, 46], ⟨479, true, (24143/200000)⟩⟩, ⟨.polynomial 46, [30, 3, 25, 69, 57, 13, 47], ⟨789, true, (115841/1000000)⟩⟩, ⟨.polynomial 6, [64, 67, 10, 6, 62, 22, 41], ⟨46, true, (156311/1000000)⟩⟩, ⟨.polynomial 47, [53, 72, 3, 71, 56, 70, 38], ⟨79, true, (93519/1000000)⟩⟩, ⟨.polynomial 48, [35, 14, 9, 65, 10, 64, 46], ⟨689, true, (31089/250000)⟩⟩, ⟨.polynomial 8, [57, 29, 53, 15, 13, 61, 43], ⟨478, true, (138291/1000000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (138291/1000000)⟩, ⟨689, true, (31089/250000)⟩, ⟨79, true, (93519/1000000)⟩, ⟨46, true, (156311/1000000)⟩, ⟨789, true, (115841/1000000)⟩, ⟨479, true, (24143/200000)⟩, ⟨149, true, (121709/1000000)⟩, ⟨589, true, (132921/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [22, 54, 76, 35, 38, 0, 48], ⟨78, true, (152259/1000000)⟩⟩, ⟨.polynomial 53, [11, 72, 65], ⟨38, true, (281039/1000000)⟩⟩, ⟨.polynomial 54, [26, 4, 64], ⟨39, true, (201009/500000)⟩⟩, ⟨.polynomial 16, [78, 5, 8], ⟨49, true, (153617/500000)⟩⟩, ⟨.polynomial 17, [78, 3, 32], ⟨58, true, (100903/250000)⟩⟩, ⟨.polynomial 50, [69, 68, 6], ⟨389, true, (77589/250000)⟩⟩, ⟨.polynomial 22, [64, 6, 60], ⟨148, true, (324291/1000000)⟩⟩, ⟨.polynomial 51, [42, 28], ⟨358, true, (62947/500000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (62947/500000)⟩, ⟨148, true, (324291/1000000)⟩, ⟨389, true, (77589/250000)⟩, ⟨58, true, (100903/250000)⟩, ⟨49, true, (153617/500000)⟩, ⟨39, true, (201009/500000)⟩, ⟨38, true, (281039/1000000)⟩, ⟨78, true, (152259/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [25, 57], ⟨357, true, (171229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [61, 0, 83, 33, 60, 55], ⟨378, false, (121467/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [61, 74, 81, 20, 29, 79, 70], ⟨456, true, (134123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 75, 82, 21, 86, 28, 11], ⟨467, true, (8671/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 76, 83, 22, 8, 28, 21], ⟨469, true, (205919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [63, 75, 15, 37, 8, 5, 20], ⟨578, true, (15847/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [54, 69, 37, 88, 86, 70, 26], ⟨179, true, (120879/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 68, 17, 38, 34, 4, 74], ⟨457, true, (63197/500000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (63197/500000)⟩, ⟨179, true, (120879/1000000)⟩, ⟨578, true, (15847/100000)⟩, ⟨469, true, (205919/1000000)⟩, ⟨467, true, (8671/62500)⟩, ⟨456, true, (134123/1000000)⟩, ⟨378, false, (121467/250000)⟩, ⟨357, true, (171229/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨457, true, (63197/500000)⟩, ⟨179, true, (120879/1000000)⟩, ⟨578, true, (15847/100000)⟩, ⟨469, true, (205919/1000000)⟩, ⟨467, true, (8671/62500)⟩, ⟨378, false, (121467/250000)⟩, ⟨148, true, (324291/1000000)⟩, ⟨389, true, (77589/250000)⟩, ⟨39, true, (201009/500000)⟩, ⟨38, true, (281039/1000000)⟩, ⟨78, true, (152259/1000000)⟩, ⟨79, true, (93519/1000000)⟩, ⟨46, true, (156311/1000000)⟩, ⟨789, true, (115841/1000000)⟩, ⟨149, true, (121709/1000000)⟩, ⟨59, true, (124203/1000000)⟩, ⟨37, true, (215499/1000000)⟩, ⟨167, true, (98641/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 9, 10, 13, 14, 15, 18, 19, 20, 22, 24, 40, 49, 51, 52, 53, 54, 57, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [5, 19, 40, 41, 16, 9], ⟨36, true, (47521/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [24, 14, 2, 33, 22, 10, 9], ⟨37, true, (26939/125000)⟩⟩, ⟨.polynomial 55, [1, 14, 45], ⟨34, true, (344353/1000000)⟩⟩, ⟨.polynomial 28, [33, 1, 50], ⟨357, false, (567983/1000000)⟩⟩, ⟨.polynomial 56, [3, 50, 44], ⟨38, true, (140521/500000)⟩⟩, ⟨.polynomial 57, [3, 16, 43], ⟨39, true, (402031/1000000)⟩⟩, ⟨.polynomial 29, [54, 53, 6], ⟨45, true, (156197/500000)⟩⟩, ⟨.polynomial 30, [54, 17, 9], ⟨58, true, (403729/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (403729/1000000)⟩, ⟨45, true, (156197/500000)⟩, ⟨39, true, (402031/1000000)⟩, ⟨38, true, (140521/500000)⟩, ⟨357, false, (567983/1000000)⟩, ⟨34, true, (344353/1000000)⟩, ⟨37, true, (26939/125000)⟩, ⟨36, true, (47521/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [51, 49, 12], ⟨347, true, (5074/15625)⟩⟩, ⟨.polynomial 32, [52, 48, 12], ⟨349, true, (391919/1000000)⟩⟩, ⟨.polynomial 38, [44, 12, 42], ⟨158, true, (34447/100000)⟩⟩, ⟨.polynomial 39, [28, 12, 42], ⟨169, true, (7813/25000)⟩⟩, ⟨.polynomial 40, [44, 13, 25], ⟨189, true, (8243/25000)⟩⟩, ⟨.polynomial 52, [11, 53, 8, 54, 18], ⟨36, true, (19009/200000)⟩⟩, ⟨.polynomial 42, [51, 28, 50, 20, 36], ⟨489, true, (135549/1000000)⟩⟩, ⟨.polynomial 44, [52, 48, 51, 4, 37], ⟨589, true, (33239/250000)⟩⟩]
def state36 : List Endpoint := [⟨589, true, (33239/250000)⟩, ⟨489, true, (135549/1000000)⟩, ⟨36, true, (19009/200000)⟩, ⟨189, true, (8243/25000)⟩, ⟨169, true, (7813/25000)⟩, ⟨158, true, (34447/100000)⟩, ⟨349, true, (391919/1000000)⟩, ⟨347, true, (5074/15625)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [7, 31, 54, 9, 6, 63, 46], ⟨479, true, (120747/1000000)⟩⟩, ⟨.polynomial 46, [35, 32, 24, 64, 55, 9, 47], ⟨789, true, (115877/1000000)⟩⟩, ⟨.polynomial 48, [38, 8, 5, 61, 6, 60, 44], ⟨689, true, (124399/1000000)⟩⟩, ⟨.polynomial 8, [54, 26, 51, 9, 25, 57, 43], ⟨478, true, (138363/1000000)⟩⟩, ⟨.polynomial 13, [17, 52, 69, 38, 41, 0, 46], ⟨78, true, (3807/25000)⟩⟩, ⟨.polynomial 53, [7, 67, 61], ⟨38, true, (56209/200000)⟩⟩, ⟨.polynomial 16, [70, 33, 5], ⟨49, true, (153633/500000)⟩⟩, ⟨.polynomial 17, [70, 2, 25], ⟨58, true, (323/800)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (323/800)⟩, ⟨49, true, (153633/500000)⟩, ⟨38, true, (56209/200000)⟩, ⟨78, true, (3807/25000)⟩, ⟨478, true, (138363/1000000)⟩, ⟨689, true, (124399/1000000)⟩, ⟨789, true, (115877/1000000)⟩, ⟨479, true, (120747/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [64, 63, 5], ⟨389, true, (310399/1000000)⟩⟩, ⟨.polynomial 22, [60, 5, 57], ⟨148, true, (324363/1000000)⟩⟩, ⟨.polynomial 58, [58, 27, 8], ⟨189, true, (82439/250000)⟩⟩, ⟨.polynomial 51, [45, 23], ⟨358, true, (125897/1000000)⟩⟩, ⟨.polynomial 24, [19, 55], ⟨357, true, (85637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [59, 0, 76, 27, 58, 54], ⟨378, false, (242933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [59, 70, 76, 16, 78, 21, 10], ⟨467, true, (138763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [60, 71, 77, 17, 8, 21, 16], ⟨469, true, (102997/500000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (102997/500000)⟩, ⟨467, true, (138763/1000000)⟩, ⟨378, false, (242933/500000)⟩, ⟨357, true, (85637/500000)⟩, ⟨358, true, (125897/1000000)⟩, ⟨189, true, (82439/250000)⟩, ⟨148, true, (324363/1000000)⟩, ⟨389, true, (310399/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨469, true, (102997/500000)⟩, ⟨467, true, (138763/1000000)⟩, ⟨378, false, (242933/500000)⟩, ⟨358, true, (125897/1000000)⟩, ⟨189, true, (82439/250000)⟩, ⟨148, true, (324363/1000000)⟩, ⟨389, true, (310399/1000000)⟩, ⟨58, true, (323/800)⟩, ⟨38, true, (56209/200000)⟩, ⟨78, true, (3807/25000)⟩, ⟨789, true, (115877/1000000)⟩, ⟨589, true, (33239/250000)⟩, ⟨169, true, (7813/25000)⟩, ⟨45, true, (156197/500000)⟩, ⟨39, true, (402031/1000000)⟩, ⟨37, true, (26939/125000)⟩, ⟨179, true, (120879/1000000)⟩, ⟨79, true, (93519/1000000)⟩, ⟨149, true, (121709/1000000)⟩, ⟨59, true, (124203/1000000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 14, 16, 20, 25, 26, 30, 33, 43, 46, 47, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [28, 35, 17, 15, 7, 3, 11], ⟨578, true, (4953/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [3, 22, 38, 39, 16, 9], ⟨36, true, (47523/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [27, 12, 18, 33, 25, 10, 16], ⟨37, true, (107757/500000)⟩⟩, ⟨.polynomial 56, [1, 46, 40], ⟨38, true, (140523/500000)⟩⟩, ⟨.polynomial 57, [1, 21, 39], ⟨39, true, (402033/1000000)⟩⟩, ⟨.polynomial 30, [49, 14, 4], ⟨58, true, (6309/15625)⟩⟩, ⟨.polynomial 31, [46, 44, 7], ⟨347, true, (324763/1000000)⟩⟩, ⟨.polynomial 32, [47, 43, 7], ⟨349, true, (195997/500000)⟩⟩]
def state39 : List Endpoint := [⟨349, true, (195997/500000)⟩, ⟨347, true, (324763/1000000)⟩, ⟨58, true, (6309/15625)⟩, ⟨39, true, (402033/1000000)⟩, ⟨38, true, (140523/500000)⟩, ⟨37, true, (107757/500000)⟩, ⟨36, true, (47523/500000)⟩, ⟨578, true, (4953/31250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [42, 26, 41, 13, 32], ⟨489, true, (13557/100000)⟩⟩, ⟨.polynomial 45, [2, 28, 44, 22, 1, 53, 39], ⟨479, true, (120759/1000000)⟩⟩, ⟨.polynomial 46, [30, 29, 16, 54, 45, 4, 40], ⟨789, true, (57943/500000)⟩⟩, ⟨.polynomial 48, [33, 3, 15, 51, 23, 50, 38], ⟨689, true, (62207/500000)⟩⟩, ⟨.polynomial 8, [44, 18, 43, 4, 17, 47, 38], ⟨478, true, (34597/250000)⟩⟩, ⟨.polynomial 16, [58, 30, 3], ⟨49, true, (153639/500000)⟩⟩, ⟨.polynomial 50, [51, 50, 2], ⟨389, true, (155207/500000)⟩⟩, ⟨.polynomial 22, [47, 2, 46], ⟨148, true, (81097/250000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (81097/250000)⟩, ⟨389, true, (155207/500000)⟩, ⟨49, true, (153639/500000)⟩, ⟨478, true, (34597/250000)⟩, ⟨689, true, (62207/500000)⟩, ⟨789, true, (57943/500000)⟩, ⟨479, true, (120759/1000000)⟩, ⟨489, true, (13557/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [47, 32, 5], ⟨189, true, (65953/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [46, 54, 60, 15, 62, 10, 4], ⟨467, true, (34693/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [47, 55, 61, 16, 4, 10, 9], ⟨469, true, (206023/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [44, 8, 35, 50, 42, 15, 14], ⟨37, true, (43103/200000)⟩⟩, ⟨.polynomial 31, [60, 58, 2], ⟨347, true, (81193/250000)⟩⟩, ⟨.polynomial 32, [61, 57, 2], ⟨349, true, (392023/1000000)⟩⟩, ⟨.polynomial 52, [2, 59, 18, 60, 24], ⟨36, true, (95047/1000000)⟩⟩, ⟨.polynomial 42, [57, 41, 56, 7, 47], ⟨489, true, (67789/500000)⟩⟩]
def state41 : List Endpoint := [⟨489, true, (67789/500000)⟩, ⟨36, true, (95047/1000000)⟩, ⟨349, true, (392023/1000000)⟩, ⟨347, true, (81193/250000)⟩, ⟨37, true, (43103/200000)⟩, ⟨469, true, (206023/1000000)⟩, ⟨467, true, (34693/250000)⟩, ⟨189, true, (65953/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨489, true, (67789/500000)⟩, ⟨36, true, (95047/1000000)⟩, ⟨349, true, (392023/1000000)⟩, ⟨347, true, (81193/250000)⟩, ⟨189, true, (65953/200000)⟩, ⟨148, true, (81097/250000)⟩, ⟨389, true, (155207/500000)⟩, ⟨169, true, (7813/25000)⟩, ⟨45, true, (156197/500000)⟩, ⟨79, true, (93519/1000000)⟩, ⟨59, true, (124203/1000000)⟩, ⟨168, true, (12581/100000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨38, false, (388538035649/687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 7, 8, 9, 36, 37, 41, 43, 46, 48, 50, 51, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [3, 10, 19, 8, 2, 28, 16], ⟨479, true, (120763/1000000)⟩⟩, ⟨.polynomial 48, [12, 3, 5, 25, 8, 24, 15], ⟨689, true, (124419/1000000)⟩⟩, ⟨.polynomial 8, [20, 8, 19, 4, 7, 21, 15], ⟨478, true, (69199/500000)⟩⟩, ⟨.polynomial 16, [32, 12, 2], ⟨49, true, (153641/500000)⟩⟩, ⟨.polynomial 50, [25, 24, 2], ⟨389, true, (310419/1000000)⟩⟩, ⟨.polynomial 22, [23, 2, 22], ⟨148, true, (162199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [21, 27, 33, 7, 36, 31, 0], ⟨146, true, (354927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [22, 28, 34, 8, 36, 10, 4], ⟨467, true, (5551/40000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (5551/40000)⟩, ⟨146, true, (354927/1000000)⟩, ⟨148, true, (162199/500000)⟩, ⟨389, true, (310419/1000000)⟩, ⟨49, true, (153641/500000)⟩, ⟨478, true, (69199/500000)⟩, ⟨689, true, (124419/1000000)⟩, ⟨479, true, (120763/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [23, 29, 35, 9, 4, 10, 8], ⟨469, true, (206033/1000000)⟩⟩, ⟨.polynomial 31, [33, 31, 1], ⟨347, true, (12991/40000)⟩⟩, ⟨.polynomial 32, [34, 30, 1], ⟨349, true, (392033/1000000)⟩⟩, ⟨.polynomial 8, [29, 6, 28, 0, 5, 30, 24], ⟨478, true, (138401/1000000)⟩⟩, ⟨.polynomial 22, [30, 0, 29], ⟨148, true, (324401/1000000)⟩⟩]
def state43 : List Endpoint := [⟨148, true, (324401/1000000)⟩, ⟨478, true, (138401/1000000)⟩, ⟨349, true, (392033/1000000)⟩, ⟨347, true, (12991/40000)⟩, ⟨469, true, (206033/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-324401/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-12991/40000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-354927/1000000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]
def factor7 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation8
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation8
def factor8 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation9
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation9
def factor9 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation11
def factor11 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (324401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((324401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨347, true, (12991/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((12991/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (354927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((354927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((414429/1000000),(210423/250000)), ((31/251),(50247/100000)), ((31/251),(616357/1000000)), ((191863/500000),(156699/200000)), ((709429/1000000),1), ((31/251),(276047/500000)), ((31/251),(31657/55000)), ((709429/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((13009/25000),(220/251)), ((262893/500000),(220/251)), ((262893/500000),(220/251)), ((262893/500000),(220/251)), ((49259/125000),(220/251)), ((31/251),(16299/31250)), ((31/251),(621283/1000000)), ((313149/1000000),(156699/200000)), ((10882/15625),1), ((31/251),(276047/500000)), ((31/251),(31657/55000)), ((10882/15625),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(558181/1000000)⟩, ⟨1,11,false,(276047/500000)⟩, ⟨2,3,true,(262893/500000)⟩, ⟨3,8,false,(621283/1000000)⟩, ⟨4,7,false,(16299/31250)⟩, ⟨5,5,true,(262893/500000)⟩, ⟨6,2,true,(13009/25000)⟩, ⟨7,4,true,(262893/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((13009/25000),(220/251)), ((529671/1000000),(220/251)), ((262893/500000),(220/251)), ((529671/1000000),(220/251)), ((203709/500000),(210971/250000)), ((31/251),(16299/31250)), ((31/251),(621283/1000000)), ((186503/500000),(156699/200000)), ((351209/500000),1), ((31/251),(276047/500000)), ((31/251),(31657/55000)), ((351209/500000),1)]
def cutGroup1 : List Cut := [⟨8,1,false,(470329/1000000)⟩, ⟨8,3,true,(529671/1000000)⟩, ⟨9,6,true,(203709/500000)⟩, ⟨10,9,true,(186503/500000)⟩, ⟨11,10,true,(351209/500000)⟩, ⟨11,13,true,(351209/500000)⟩, ⟨12,5,true,(529671/1000000)⟩, ⟨13,6,false,(210971/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((262893/500000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((25719/62500),(210971/250000)), ((31/251),(126503/250000)), ((31/251),(123337/200000)), ((190277/500000),(156699/200000)), ((88313/125000),1), ((31/251),(276047/500000)), ((31/251),(31657/55000)), ((88313/125000),1)]
def cutGroup2 : List Cut := [⟨3,8,false,(123337/200000)⟩, ⟨14,7,false,(126503/250000)⟩, ⟨6,2,true,(262893/500000)⟩, ⟨7,4,true,(529671/1000000)⟩, ⟨9,6,true,(25719/62500)⟩, ⟨10,9,true,(190277/500000)⟩, ⟨11,10,true,(88313/125000)⟩, ⟨11,13,true,(88313/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((414429/1000000),(210423/250000)), ((31/251),(50247/100000)), ((31/251),(616357/1000000)), ((190277/500000),(156699/200000)), ((88313/125000),1), ((31/251),(276047/500000)), ((31/251),(31657/55000)), ((88313/125000),1)]
def cutGroup3 : List Cut := [⟨2,3,true,(531951/1000000)⟩, ⟨13,6,false,(210423/250000)⟩, ⟨3,8,false,(616357/1000000)⟩, ⟨14,7,false,(50247/100000)⟩, ⟨5,5,true,(531951/1000000)⟩, ⟨6,2,true,(529671/1000000)⟩, ⟨7,4,true,(531951/1000000)⟩, ⟨9,6,true,(414429/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨10,9,true,(191863/500000)⟩, ⟨11,10,true,(709429/1000000)⟩, ⟨11,13,true,(709429/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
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
  exact coordinate_bounds p hbox hs hstate43


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,4) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6199371433291/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2282199/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((741488432819/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((1072638809/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6979579001/171875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((892467652811/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,7,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht6 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52041889269/63001000000)⟩, ⟨149, false, (468049/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (165464542533349/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (531951/1000000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨34, true, (85301712548371/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (52041889269/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52041889269/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (468049/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((468049/1000000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,3,8) true (3097275511207/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3097275511207/5500000000000))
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
    floor_seed hs (2,4,1) true (531951/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531951/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (133018101/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-133018101/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (85301712548371/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-85301712548371/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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

def steps0 : List Step := [⟨.polynomial 0, [71, 53, 70, 54, 20], ⟨123, true, (54651/500000)⟩⟩, ⟨.polynomial 1, [52, 43, 51, 46, 9], ⟨136, true, (109507/1000000)⟩⟩, ⟨.polynomial 2, [72, 53, 66, 1, 13], ⟨13, true, (27107/250000)⟩⟩, ⟨.polynomial 3, [0, 37, 67, 49, 12], ⟨18, true, (123323/1000000)⟩⟩, ⟨.polynomial 4, [55, 34, 49, 42, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [56, 29, 51, 40, 8], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [67, 54, 63, 57, 2, 56, 25], ⟨168, true, (50433/500000)⟩⟩, ⟨.polynomial 7, [42, 46, 31, 54, 41, 47, 11], ⟨478, true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨478, true, (112813/1000000)⟩, ⟨168, true, (50433/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨18, true, (123323/1000000)⟩, ⟨13, true, (27107/250000)⟩, ⟨136, true, (109507/1000000)⟩, ⟨123, true, (54651/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 3, 47, 43, 48, 42, 17], ⟨789, true, (95159/1000000)⟩⟩, ⟨.polynomial 9, [59, 31, 51, 43, 56, 2, 14], ⟨469, true, (115993/1000000)⟩⟩, ⟨.polynomial 10, [62, 67, 75, 53, 78, 43, 29], ⟨568, true, (51659/500000)⟩⟩, ⟨.polynomial 11, [62, 68, 75, 54, 8, 44, 30], ⟨168, true, (4793/40000)⟩⟩, ⟨.polynomial 12, [81, 36, 76, 53, 9, 4, 21], ⟨78, true, (17353/125000)⟩⟩, ⟨.polynomial 13, [65, 36, 51, 53, 64, 40, 20], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 14, [77, 69, 0], ⟨49, true, (57169/200000)⟩⟩, ⟨.polynomial 15, [77, 2, 43], ⟨58, true, (40603/125000)⟩⟩]
def state1 : List Endpoint := [⟨58, true, (40603/125000)⟩, ⟨49, true, (57169/200000)⟩, ⟨479, true, (19969/200000)⟩, ⟨78, true, (17353/125000)⟩, ⟨168, true, (4793/40000)⟩, ⟨568, true, (51659/500000)⟩, ⟨469, true, (115993/1000000)⟩, ⟨789, true, (95159/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 71, 7], ⟨89, true, (326983/1000000)⟩⟩, ⟨.polynomial 17, [26, 11, 52], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 18, [68, 60, 8], ⟨349, true, (301993/1000000)⟩⟩, ⟨.polynomial 19, [17, 62, 7], ⟨138, true, (80583/250000)⟩⟩, ⟨.polynomial 20, [55, 12, 44], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 21, [85, 36], ⟨15, true, (24803/250000)⟩⟩, ⟨.polynomial 22, [71, 32], ⟨357, true, (151059/1000000)⟩⟩, ⟨.polynomial 23, [2, 23], ⟨489, true, (97267/1000000)⟩⟩]
def state2 : List Endpoint := [⟨489, true, (97267/1000000)⟩, ⟨357, true, (151059/1000000)⟩, ⟨15, true, (24803/250000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (80583/250000)⟩, ⟨349, true, (301993/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨89, true, (326983/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 25, [76], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, false⟩, [43, 69, 83, 93, 44, 39], ⟨56, false, (365873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [44, 70, 84, 94, 43, 39], ⟨69, false, (90701/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [45, 71, 85, 95, 93, 80, 65], ⟨456, true, (64377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [46, 72, 86, 96, 92, 78, 21], ⟨467, true, (126989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [47, 73, 87, 97, 15, 11, 6], ⟨469, true, (162219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 74, 88, 98, 91, 25, 55], ⟨167, true, (97487/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (97487/1000000)⟩, ⟨469, true, (162219/1000000)⟩, ⟨467, true, (126989/1000000)⟩, ⟨456, true, (64377/500000)⟩, ⟨69, false, (90701/125000)⟩, ⟨56, false, (365873/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [49, 75, 89, 99, 15, 71], ⟨689, true, (4003/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [47, 68, 93, 96, 90, 66, 21], ⟨678, true, (96313/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 63, 92, 96, 93, 64, 59], ⟨179, true, (116639/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 56, 90, 93, 100, 6, 71], ⟨457, true, (121421/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 57, 91, 94, 20, 25, 62], ⟨578, true, (62017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 7, 81, 87, 34, 101, 97], ⟨16, true, (122031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [20, 8, 82, 88, 89, 32], ⟨136, true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [47, 8, 81, 89, 43, 41], ⟨169, false, (146841/250000)⟩⟩]
def state4 : List Endpoint := [⟨169, false, (146841/250000)⟩, ⟨136, true, (114149/1000000)⟩, ⟨16, true, (122031/1000000)⟩, ⟨578, true, (62017/500000)⟩, ⟨457, true, (121421/1000000)⟩, ⟨179, true, (116639/1000000)⟩, ⟨678, true, (96313/1000000)⟩, ⟨689, true, (4003/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, false, (146841/250000)⟩, ⟨136, true, (114149/1000000)⟩, ⟨16, true, (122031/1000000)⟩, ⟨578, true, (62017/500000)⟩, ⟨457, true, (121421/1000000)⟩, ⟨179, true, (116639/1000000)⟩, ⟨678, true, (96313/1000000)⟩, ⟨689, true, (4003/40000)⟩, ⟨167, true, (97487/1000000)⟩, ⟨469, true, (162219/1000000)⟩, ⟨467, true, (126989/1000000)⟩, ⟨69, false, (90701/125000)⟩, ⟨56, false, (365873/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (151059/1000000)⟩, ⟨15, true, (24803/250000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (80583/250000)⟩, ⟨78, true, (17353/125000)⟩, ⟨168, true, (4793/40000)⟩, ⟨568, true, (51659/500000)⟩, ⟨789, true, (95159/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨13, true, (27107/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52041889269/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨34, true, (85301712548371/251000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 27, 28, 29, 31, 34, 37, 40, 41, 43, 45, 46, 47, 49, 50, 51, 54, 56, 57, 58, 59, 61, 64, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 82, 83, 84, 88, 90, 91, 92, 96, 97, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [30, 45, 23, 15, 55, 49, 17], ⟨478, true, (12847/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [28, 41, 0, 48, 32, 56], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [29, 42, 1, 49, 59, 20], ⟨137, true, (5021/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 43, 6, 48, 71, 27, 69], ⟨37, true, (10943/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [4, 43, 9, 12, 48, 25, 45], ⟨578, true, (124499/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [30, 27, 10, 45, 7, 65, 64], ⟨67, true, (122073/1000000)⟩⟩, ⟨.polynomial 26, [43, 2, 69], ⟨357, false, (608407/1000000)⟩⟩, ⟨.polynomial 27, [71, 70, 11], ⟨45, true, (307421/1000000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (307421/1000000)⟩, ⟨357, false, (608407/1000000)⟩, ⟨67, true, (122073/1000000)⟩, ⟨578, true, (124499/1000000)⟩, ⟨37, true, (10943/62500)⟩, ⟨137, true, (5021/40000)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (12847/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [71, 27, 3], ⟨58, true, (356323/1000000)⟩⟩, ⟨.polynomial 29, [65, 63, 19], ⟨347, true, (312989/1000000)⟩⟩, ⟨.polynomial 30, [66, 62, 19], ⟨349, true, (348219/1000000)⟩⟩, ⟨.polynomial 31, [12, 64, 31], ⟨138, true, (163487/500000)⟩⟩, ⟨.polynomial 32, [9, 63, 17], ⟨139, true, (83791/250000)⟩⟩, ⟨.polynomial 33, [67, 66, 19], ⟨378, true, (282313/1000000)⟩⟩, ⟨.polynomial 34, [67, 66, 21], ⟨389, true, (11443/40000)⟩⟩, ⟨.polynomial 35, [62, 14, 55], ⟨148, true, (31447/100000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (31447/100000)⟩, ⟨389, true, (11443/40000)⟩, ⟨378, true, (282313/1000000)⟩, ⟨139, true, (83791/250000)⟩, ⟨138, true, (163487/500000)⟩, ⟨349, true, (348219/1000000)⟩, ⟨347, true, (312989/1000000)⟩, ⟨58, true, (356323/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [61, 11, 56], ⟨158, true, (310499/1000000)⟩⟩, ⟨.polynomial 37, [25, 22, 56], ⟨169, true, (153563/500000)⟩⟩, ⟨.polynomial 38, [58, 23, 40], ⟨189, true, (152399/500000)⟩⟩, ⟨.polynomial 39, [76, 73, 75, 16, 17], ⟨136, true, (58763/500000)⟩⟩, ⟨.polynomial 40, [12, 63, 36, 68, 33], ⟨59, true, (1931/15625)⟩⟩, ⟨.polynomial 41, [70, 64, 69, 4, 34], ⟨589, true, (15329/125000)⟩⟩, ⟨.polynomial 2, [92, 79, 87, 36, 55], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 4, [80, 66, 10, 73, 53], ⟨149, true, (3777/31250)⟩⟩]
def state7 : List Endpoint := [⟨149, true, (3777/31250)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (15329/125000)⟩, ⟨59, true, (1931/15625)⟩, ⟨136, true, (58763/500000)⟩, ⟨189, true, (152399/500000)⟩, ⟨169, true, (153563/500000)⟩, ⟨158, true, (310499/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [81, 64, 12, 71, 51], ⟨137, true, (63049/500000)⟩⟩, ⟨.polynomial 42, [11, 4, 10, 88, 76, 16, 62], ⟨789, true, (53983/500000)⟩⟩, ⟨.polynomial 43, [69, 90, 2, 89, 74, 88, 39], ⟨79, true, (46631/500000)⟩⟩, ⟨.polynomial 44, [47, 16, 8, 83, 9, 82, 58], ⟨689, true, (28133/250000)⟩⟩, ⟨.polynomial 11, [85, 88, 93, 81, 5, 74, 66], ⟨168, true, (12581/100000)⟩⟩, ⟨.polynomial 12, [98, 69, 94, 15, 6, 28, 60], ⟨78, true, (149733/1000000)⟩⟩, ⟨.polynomial 15, [93, 0, 25], ⟨58, true, (5738/15625)⟩⟩, ⟨.polynomial 45, [25, 4, 70], ⟨69, true, (61667/200000)⟩⟩]
def state8 : List Endpoint := [⟨69, true, (61667/200000)⟩, ⟨58, true, (5738/15625)⟩, ⟨78, true, (149733/1000000)⟩, ⟨168, true, (12581/100000)⟩, ⟨689, true, (28133/250000)⟩, ⟨79, true, (46631/500000)⟩, ⟨789, true, (53983/500000)⟩, ⟨137, true, (63049/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨69, true, (61667/200000)⟩, ⟨58, true, (5738/15625)⟩, ⟨78, true, (149733/1000000)⟩, ⟨168, true, (12581/100000)⟩, ⟨689, true, (28133/250000)⟩, ⟨79, true, (46631/500000)⟩, ⟨789, true, (53983/500000)⟩, ⟨137, true, (63049/500000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (15329/125000)⟩, ⟨136, true, (58763/500000)⟩, ⟨169, true, (153563/500000)⟩, ⟨148, true, (31447/100000)⟩, ⟨378, true, (282313/1000000)⟩, ⟨347, true, (312989/1000000)⟩, ⟨45, true, (307421/1000000)⟩, ⟨357, false, (608407/1000000)⟩, ⟨67, true, (122073/1000000)⟩, ⟨37, true, (10943/62500)⟩, ⟨347, false, (1297/2000)⟩, ⟨478, true, (12847/100000)⟩, ⟨69, false, (90701/125000)⟩, ⟨56, false, (365873/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (24803/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52041889269/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨34, true, (85301712548371/251000000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 18, 22, 24, 25, 26, 28, 30, 31, 43, 44, 45, 48, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [10, 49, 3], ⟨138, true, (21021/62500)⟩⟩, ⟨.polynomial 46, [50, 49, 5], ⟨389, true, (74633/250000)⟩⟩, ⟨.polynomial 47, [15, 18], ⟨358, true, (114413/1000000)⟩⟩, ⟨.polynomial 22, [17, 35], ⟨357, true, (169461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [40, 0, 62, 22, 39, 33], ⟨378, false, (484793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [40, 54, 60, 67, 20, 59, 50], ⟨456, true, (16681/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [41, 55, 61, 68, 65, 20, 26], ⟨467, true, (135187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [42, 56, 62, 69, 64, 14, 45], ⟨167, true, (19693/200000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (19693/200000)⟩, ⟨467, true, (135187/1000000)⟩, ⟨456, true, (16681/125000)⟩, ⟨378, false, (484793/1000000)⟩, ⟨357, true, (169461/1000000)⟩, ⟨358, true, (114413/1000000)⟩, ⟨389, true, (74633/250000)⟩, ⟨138, true, (21021/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [42, 55, 13, 26, 9, 5, 17], ⟨578, true, (7207/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [42, 52, 66, 68, 64, 51, 12], ⟨678, true, (24263/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [32, 49, 27, 68, 66, 50, 21], ⟨179, true, (120213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 48, 16, 28, 26, 5, 55], ⟨457, true, (1571/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [31, 5, 62, 64, 20, 72, 69], ⟨16, true, (2683/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [32, 6, 63, 65, 66, 20], ⟨136, true, (14701/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 55, 21, 10, 65, 59, 26], ⟨478, true, (67909/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [42, 53, 0, 58, 68, 14], ⟨137, true, (63627/500000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (63627/500000)⟩, ⟨478, true, (67909/500000)⟩, ⟨136, true, (14701/125000)⟩, ⟨16, true, (2683/20000)⟩, ⟨457, true, (1571/12500)⟩, ⟨179, true, (120213/1000000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (7207/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [42, 54, 7, 57, 79, 24, 77], ⟨37, true, (216943/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [42, 23, 6, 55, 4, 72, 17], ⟨67, true, (64231/500000)⟩⟩, ⟨.polynomial 26, [54, 1, 76], ⟨357, false, (70819/125000)⟩⟩, ⟨.polynomial 27, [78, 77, 7], ⟨45, true, (974/3125)⟩⟩, ⟨.polynomial 28, [78, 22, 11], ⟨58, true, (386873/1000000)⟩⟩, ⟨.polynomial 29, [73, 71, 14], ⟨347, true, (321187/1000000)⟩⟩, ⟨.polynomial 31, [8, 71, 25], ⟨138, true, (168209/500000)⟩⟩, ⟨.polynomial 32, [7, 70, 12], ⟨139, true, (340467/1000000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (340467/1000000)⟩, ⟨138, true, (168209/500000)⟩, ⟨347, true, (321187/1000000)⟩, ⟨58, true, (386873/1000000)⟩, ⟨45, true, (974/3125)⟩, ⟨357, false, (70819/125000)⟩, ⟨67, true, (64231/500000)⟩, ⟨37, true, (216943/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [74, 73, 14], ⟨378, true, (70763/250000)⟩⟩, ⟨.polynomial 35, [68, 10, 63], ⟨148, true, (160909/500000)⟩⟩, ⟨.polynomial 36, [67, 17, 64], ⟨158, true, (16507/50000)⟩⟩, ⟨.polynomial 37, [19, 16, 64], ⟨169, true, (155839/500000)⟩⟩, ⟨.polynomial 48, [11, 77, 89, 78, 23], ⟨36, true, (47569/500000)⟩⟩, ⟨.polynomial 39, [82, 79, 81, 13, 48], ⟨136, true, (58887/500000)⟩⟩, ⟨.polynomial 40, [10, 70, 54, 74, 53], ⟨59, true, (62439/500000)⟩⟩, ⟨.polynomial 41, [76, 71, 75, 4, 54], ⟨589, true, (128601/1000000)⟩⟩]
def state12 : List Endpoint := [⟨589, true, (128601/1000000)⟩, ⟨59, true, (62439/500000)⟩, ⟨136, true, (58887/500000)⟩, ⟨36, true, (47569/500000)⟩, ⟨169, true, (155839/500000)⟩, ⟨158, true, (16507/50000)⟩, ⟨148, true, (160909/500000)⟩, ⟨378, true, (70763/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨589, true, (128601/1000000)⟩, ⟨59, true, (62439/500000)⟩, ⟨136, true, (58887/500000)⟩, ⟨36, true, (47569/500000)⟩, ⟨169, true, (155839/500000)⟩, ⟨148, true, (160909/500000)⟩, ⟨378, true, (70763/250000)⟩, ⟨139, true, (340467/1000000)⟩, ⟨138, true, (168209/500000)⟩, ⟨347, true, (321187/1000000)⟩, ⟨58, true, (386873/1000000)⟩, ⟨357, false, (70819/125000)⟩, ⟨67, true, (64231/500000)⟩, ⟨37, true, (216943/1000000)⟩, ⟨478, true, (67909/500000)⟩, ⟨16, true, (2683/20000)⟩, ⟨678, true, (24263/250000)⟩, ⟨578, true, (7207/50000)⟩, ⟨389, true, (74633/250000)⟩, ⟨168, true, (12581/100000)⟩, ⟨13, true, (81223/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, false, (365873/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52041889269/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩, ⟨34, true, (85301712548371/251000000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 22, 23, 30, 35, 40, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [49, 38, 7, 43, 29], ⟨149, true, (121611/1000000)⟩⟩, ⟨.polynomial 5, [50, 37, 9, 41, 27], ⟨137, true, (3977/31250)⟩⟩, ⟨.polynomial 42, [8, 3, 20, 55, 46, 12, 36], ⟨789, true, (28263/250000)⟩⟩, ⟨.polynomial 49, [52, 53, 8, 6, 50, 18, 30], ⟨46, true, (19499/125000)⟩⟩, ⟨.polynomial 43, [42, 58, 3, 57, 45, 56, 27], ⟨79, true, (93489/1000000)⟩⟩, ⟨.polynomial 12, [62, 41, 60, 11, 25, 19, 35], ⟨78, true, (15133/100000)⟩⟩, ⟨.polynomial 50, [9, 56, 51], ⟨38, true, (140569/500000)⟩⟩, ⟨.polynomial 15, [60, 1, 24], ⟨58, true, (38847/100000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (38847/100000)⟩, ⟨38, true, (140569/500000)⟩, ⟨78, true, (15133/100000)⟩, ⟨79, true, (93489/1000000)⟩, ⟨46, true, (19499/125000)⟩, ⟨789, true, (28263/250000)⟩, ⟨137, true, (3977/31250)⟩, ⟨149, true, (121611/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 45, [20, 3, 43], ⟨69, true, (314951/1000000)⟩⟩, ⟨.polynomial 19, [11, 54, 28], ⟨138, true, (42073/125000)⟩⟩, ⟨.polynomial 47, [16, 21], ⟨358, true, (126293/1000000)⟩⟩, ⟨.polynomial 22, [20, 42], ⟨357, true, (1739/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [46, 0, 65, 25, 45, 40], ⟨378, false, (120087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [46, 58, 63, 16, 67, 22, 27], ⟨467, true, (137917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 59, 64, 17, 66, 12, 50], ⟨167, true, (49329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [47, 59, 10, 28, 7, 4, 15], ⟨578, true, (155939/1000000)⟩⟩]
def state14 : List Endpoint := [⟨578, true, (155939/1000000)⟩, ⟨167, true, (49329/500000)⟩, ⟨467, true, (137917/1000000)⟩, ⟨378, false, (120087/250000)⟩, ⟨357, true, (1739/10000)⟩, ⟨358, true, (126293/1000000)⟩, ⟨138, true, (42073/125000)⟩, ⟨69, true, (314951/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [38, 53, 28, 69, 67, 54, 20], ⟨179, true, (15099/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 3, 63, 65, 37, 72, 69], ⟨16, true, (67221/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 57, 16, 6, 65, 60, 23], ⟨478, true, (69199/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [6, 35, 64, 65, 32, 12], ⟨36, true, (96433/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [46, 56, 1, 60, 69, 10], ⟨137, true, (25457/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 57, 5, 60, 77, 41, 14], ⟨37, true, (6787/31250)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [46, 19, 5, 58, 4, 72, 13], ⟨67, true, (25941/200000)⟩⟩, ⟨.polynomial 51, [3, 19, 71], ⟨34, true, (13817/40000)⟩⟩]
def state15 : List Endpoint := [⟨34, true, (13817/40000)⟩, ⟨67, true, (25941/200000)⟩, ⟨37, true, (6787/31250)⟩, ⟨137, true, (25457/200000)⟩, ⟨36, true, (96433/1000000)⟩, ⟨478, true, (69199/500000)⟩, ⟨16, true, (67221/500000)⟩, ⟨179, true, (15099/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨34, true, (13817/40000)⟩, ⟨67, true, (25941/200000)⟩, ⟨37, true, (6787/31250)⟩, ⟨137, true, (25457/200000)⟩, ⟨36, true, (96433/1000000)⟩, ⟨478, true, (69199/500000)⟩, ⟨16, true, (67221/500000)⟩, ⟨179, true, (15099/125000)⟩, ⟨578, true, (155939/1000000)⟩, ⟨167, true, (49329/500000)⟩, ⟨467, true, (137917/1000000)⟩, ⟨378, false, (120087/250000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨56, false, (365873/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (52041889269/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 40, 44, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [25, 2, 44], ⟨357, false, (566311/1000000)⟩⟩, ⟨.polynomial 52, [5, 42, 37], ⟨38, true, (282433/1000000)⟩⟩, ⟨.polynomial 29, [41, 39, 12], ⟨347, true, (323917/1000000)⟩⟩, ⟨.polynomial 32, [6, 38, 10], ⟨139, true, (341077/1000000)⟩⟩, ⟨.polynomial 35, [35, 9, 31], ⟨148, true, (162199/500000)⟩⟩, ⟨.polynomial 36, [35, 13, 32], ⟨158, true, (341939/1000000)⟩⟩, ⟨.polynomial 37, [15, 13, 32], ⟨169, true, (6249/20000)⟩⟩, ⟨.polynomial 48, [9, 43, 5, 44, 18], ⟨36, true, (9673/100000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (9673/100000)⟩, ⟨169, true, (6249/20000)⟩, ⟨158, true, (341939/1000000)⟩, ⟨148, true, (162199/500000)⟩, ⟨139, true, (341077/1000000)⟩, ⟨347, true, (323917/1000000)⟩, ⟨38, true, (282433/1000000)⟩, ⟨357, false, (566311/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [41, 37, 40, 2, 24], ⟨589, true, (132187/1000000)⟩⟩, ⟨.polynomial 4, [49, 38, 5, 43, 29], ⟨149, true, (121697/1000000)⟩⟩, ⟨.polynomial 49, [50, 51, 5, 2, 48, 16, 28], ⟨46, true, (9821/62500)⟩⟩, ⟨.polynomial 43, [40, 56, 1, 55, 43, 54, 27], ⟨79, true, (18703/200000)⟩⟩, ⟨.polynomial 12, [12, 39, 58, 24, 26, 17, 33], ⟨78, true, (381/2500)⟩⟩, ⟨.polynomial 50, [5, 54, 49], ⟨38, true, (28273/100000)⟩⟩, ⟨.polynomial 15, [58, 1, 22], ⟨58, true, (401339/1000000)⟩⟩, ⟨.polynomial 47, [27, 14], ⟨358, true, (3159/25000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (3159/25000)⟩, ⟨58, true, (401339/1000000)⟩, ⟨38, true, (28273/100000)⟩, ⟨78, true, (381/2500)⟩, ⟨79, true, (18703/200000)⟩, ⟨46, true, (9821/62500)⟩, ⟨149, true, (121697/1000000)⟩, ⟨589, true, (132187/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [13, 38], ⟨357, true, (87689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [42, 0, 61, 19, 41, 36], ⟨378, false, (240161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [42, 54, 59, 10, 63, 15, 23], ⟨467, true, (34733/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [42, 54, 7, 21, 4, 3, 10], ⟨578, true, (2474/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [35, 48, 21, 64, 62, 49, 13], ⟨179, true, (12089/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 51, 24, 4, 59, 54, 16], ⟨478, true, (1393/10000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [4, 35, 58, 59, 24, 8], ⟨36, true, (96793/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 50, 3, 53, 70, 37, 9], ⟨37, true, (217363/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (217363/1000000)⟩, ⟨36, true, (96793/1000000)⟩, ⟨478, true, (1393/10000)⟩, ⟨179, true, (12089/100000)⟩, ⟨578, true, (2474/15625)⟩, ⟨467, true, (34733/250000)⟩, ⟨378, false, (240161/500000)⟩, ⟨357, true, (87689/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (217363/1000000)⟩, ⟨36, true, (96793/1000000)⟩, ⟨478, true, (1393/10000)⟩, ⟨179, true, (12089/100000)⟩, ⟨578, true, (2474/15625)⟩, ⟨467, true, (34733/250000)⟩, ⟨378, false, (240161/500000)⟩, ⟨46, true, (9821/62500)⟩, ⟨137, true, (25457/200000)⟩, ⟨378, true, (70763/250000)⟩, ⟨678, true, (24263/250000)⟩, ⟨13, true, (81223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (52041889269/63001000000)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (133018101/251000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 13, 27, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [1, 7, 32], ⟨34, true, (346929/1000000)⟩⟩, ⟨.polynomial 26, [21, 1, 37], ⟨357, false, (141533/250000)⟩⟩, ⟨.polynomial 52, [3, 36, 31], ⟨38, true, (282793/1000000)⟩⟩, ⟨.polynomial 29, [35, 33, 8], ⟨347, true, (81233/250000)⟩⟩, ⟨.polynomial 32, [12, 32, 7], ⟨139, true, (13647/40000)⟩⟩, ⟨.polynomial 35, [29, 7, 26], ⟨148, true, (3253/10000)⟩⟩, ⟨.polynomial 36, [29, 10, 27], ⟨158, true, (21521/62500)⟩⟩, ⟨.polynomial 48, [7, 36, 4, 37, 13], ⟨36, true, (2421/25000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (2421/25000)⟩, ⟨158, true, (21521/62500)⟩, ⟨148, true, (3253/10000)⟩, ⟨139, true, (13647/40000)⟩, ⟨347, true, (81233/250000)⟩, ⟨38, true, (282793/1000000)⟩, ⟨357, false, (141533/250000)⟩, ⟨34, true, (346929/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 41, [34, 30, 33, 1, 20], ⟨589, true, (26583/200000)⟩⟩, ⟨.polynomial 4, [42, 31, 4, 36, 24], ⟨149, true, (121711/1000000)⟩⟩, ⟨.polynomial 43, [32, 47, 0, 46, 35, 45, 22], ⟨79, true, (1169/12500)⟩⟩, ⟨.polynomial 12, [10, 32, 49, 20, 22, 13, 27], ⟨78, true, (152727/1000000)⟩⟩, ⟨.polynomial 50, [4, 46, 41], ⟨38, true, (7071/25000)⟩⟩, ⟨.polynomial 15, [49, 1, 17], ⟨58, true, (404063/1000000)⟩⟩, ⟨.polynomial 47, [23, 12], ⟨358, true, (126409/1000000)⟩⟩, ⟨.polynomial 22, [11, 32], ⟨357, true, (21991/125000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (21991/125000)⟩, ⟨358, true, (126409/1000000)⟩, ⟨58, true, (404063/1000000)⟩, ⟨38, true, (7071/25000)⟩, ⟨78, true, (152727/1000000)⟩, ⟨79, true, (1169/12500)⟩, ⟨149, true, (121711/1000000)⟩, ⟨589, true, (26583/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [36, 0, 52, 16, 35, 30], ⟨378, false, (480303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 46, 51, 9, 54, 13, 19], ⟨467, true, (2176/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [36, 46, 7, 18, 4, 3, 9], ⟨578, true, (79429/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 42, 27, 3, 50, 45, 13], ⟨478, true, (69813/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [3, 30, 49, 50, 20, 7], ⟨36, true, (96853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 42, 2, 44, 60, 32, 8], ⟨37, true, (1739/8000)⟩⟩, ⟨.polynomial 52, [1, 56, 51], ⟨38, true, (282853/1000000)⟩⟩, ⟨.polynomial 29, [55, 53, 5], ⟨347, true, (20329/62500)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (20329/62500)⟩, ⟨38, true, (282853/1000000)⟩, ⟨37, true, (1739/8000)⟩, ⟨36, true, (96853/1000000)⟩, ⟨478, true, (69813/500000)⟩, ⟨578, true, (79429/500000)⟩, ⟨467, true, (2176/15625)⟩, ⟨378, false, (480303/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨347, true, (20329/62500)⟩, ⟨38, true, (282853/1000000)⟩, ⟨37, true, (1739/8000)⟩, ⟨478, true, (69813/500000)⟩, ⟨378, false, (480303/1000000)⟩, ⟨137, true, (25457/200000)⟩, ⟨678, true, (24263/250000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (117981899/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (11727903793/25000000000)⟩, ⟨38, false, (3097275511207/5500000000000)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 7, 32, 34, 36, 38, 39, 41, 43, 44, 45, 47, 48, 50, 53, 54, 55, 56, 58, 60, 61] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [15, 3, 13], ⟨148, true, (162813/500000)⟩⟩, ⟨.polynomial 48, [3, 18, 2, 19, 5], ⟨36, true, (48429/500000)⟩⟩, ⟨.polynomial 50, [0, 23, 19], ⟨38, true, (141429/500000)⟩⟩, ⟨.polynomial 22, [3, 13], ⟨357, true, (176107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [16, 0, 26, 6, 15, 12], ⟨378, false, (240151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [16, 22, 26, 3, 28, 5, 8], ⟨467, true, (8711/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 20, 11, 2, 25, 22, 5], ⟨478, true, (139739/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [2, 13, 24, 25, 9, 4], ⟨36, true, (96859/1000000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (96859/1000000)⟩, ⟨478, true, (139739/1000000)⟩, ⟨467, true, (8711/62500)⟩, ⟨378, false, (240151/500000)⟩, ⟨357, true, (176107/1000000)⟩, ⟨38, true, (141429/500000)⟩, ⟨36, true, (48429/500000)⟩, ⟨148, true, (162813/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [28, 26, 2], ⟨347, true, (5084/15625)⟩⟩, ⟨.polynomial 35, [24, 2, 22], ⟨148, true, (325739/1000000)⟩⟩, ⟨.polynomial 22, [1, 20], ⟨357, true, (22021/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [22, 28, 32, 3, 34, 2, 4], ⟨467, true, (69707/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 26, 17, 1, 31, 28, 2], ⟨478, true, (69889/500000)⟩⟩, ⟨.polynomial 29, [33, 31, 1], ⟨347, true, (162707/500000)⟩⟩, ⟨.polynomial 35, [29, 1, 27], ⟨148, true, (162889/500000)⟩⟩, ⟨.polynomial 22, [1, 25], ⟨357, true, (176189/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (176189/1000000)⟩, ⟨148, true, (162889/500000)⟩, ⟨347, true, (162707/500000)⟩, ⟨478, true, (69889/500000)⟩, ⟨467, true, (69707/500000)⟩, ⟨357, true, (22021/125000)⟩, ⟨148, true, (325739/1000000)⟩, ⟨347, true, (5084/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [27, 33, 37, 8, 39, 2, 3], ⟨467, true, (139427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 31, 22, 1, 36, 33, 2], ⟨478, true, (8737/62500)⟩⟩, ⟨.polynomial 29, [38, 36, 1], ⟨347, true, (325427/1000000)⟩⟩, ⟨.polynomial 35, [34, 1, 32], ⟨148, true, (10181/31250)⟩⟩, ⟨.polynomial 22, [1, 30], ⟨357, true, (44049/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [32, 38, 42, 13, 44, 2, 3], ⟨467, true, (17429/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [31, 36, 27, 1, 41, 38, 2], ⟨478, true, (34949/250000)⟩⟩, ⟨.polynomial 29, [43, 41, 1], ⟨347, true, (40679/125000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (40679/125000)⟩, ⟨478, true, (34949/250000)⟩, ⟨467, true, (17429/125000)⟩, ⟨357, true, (44049/250000)⟩, ⟨148, true, (10181/31250)⟩, ⟨347, true, (325427/1000000)⟩, ⟨478, true, (8737/62500)⟩, ⟨467, true, (139427/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨347, true, (40679/125000)⟩, ⟨478, true, (34949/250000)⟩, ⟨145, false, (153/500)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 31, 37, 39, 44, 45] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [4, 1, 3], ⟨148, true, (81449/250000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (81449/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-81449/250000),[])]
def factor1 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-40679/125000),[])]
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨148, true, (81449/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((81449/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨347, true, (40679/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((40679/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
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

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((208987/500000),(840527/1000000)), ((31/251),(497061/1000000)), ((31/251),(76951/125000)), ((193917/500000),(156699/200000)), ((356487/500000),1), ((31/251),(550699/1000000)), ((31/251),(31657/55000)), ((356487/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((531951/1000000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((414429/1000000),(841193/1000000)), ((31/251),(62369/125000)), ((31/251),(76951/125000)), ((191863/500000),(156699/200000)), ((709429/1000000),1), ((31/251),(550699/1000000)), ((31/251),(31657/55000)), ((709429/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(550699/1000000)⟩, ⟨1,3,true,(133357/250000)⟩, ⟨2,6,false,(841193/1000000)⟩, ⟨3,8,false,(76951/125000)⟩, ⟨4,7,false,(62369/125000)⟩, ⟨5,5,true,(133357/250000)⟩, ⟨6,2,true,(531951/1000000)⟩, ⟨7,4,true,(133357/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((531951/1000000),(220/251)), ((267189/500000),(220/251)), ((133357/250000),(220/251)), ((267189/500000),(220/251)), ((208073/500000),(840697/1000000)), ((31/251),(497747/1000000)), ((31/251),(76951/125000)), ((386007/1000000),(156699/200000)), ((355573/500000),1), ((31/251),(550699/1000000)), ((31/251),(31657/55000)), ((355573/500000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(208073/500000)⟩, ⟨9,9,true,(386007/1000000)⟩, ⟨10,10,true,(355573/500000)⟩, ⟨10,13,true,(355573/500000)⟩, ⟨1,3,true,(267189/500000)⟩, ⟨2,6,false,(840697/1000000)⟩, ⟨4,7,false,(497747/1000000)⟩, ⟨5,5,true,(267189/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((133357/250000),(220/251)), ((267493/500000),(220/251)), ((267189/500000),(220/251)), ((267189/500000),(220/251)), ((208629/500000),(840527/1000000)), ((31/251),(497747/1000000)), ((31/251),(76951/125000)), ((387119/1000000),(156699/200000)), ((356129/500000),1), ((31/251),(550699/1000000)), ((31/251),(31657/55000)), ((356129/500000),1)]
def cutGroup2 : List Cut := [⟨6,2,true,(133357/250000)⟩, ⟨7,4,true,(267189/500000)⟩, ⟨8,6,true,(208629/500000)⟩, ⟨9,9,true,(387119/1000000)⟩, ⟨10,10,true,(356129/500000)⟩, ⟨10,13,true,(356129/500000)⟩, ⟨1,3,true,(267493/500000)⟩, ⟨2,6,false,(840527/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨4,7,false,(497061/1000000)⟩, ⟨5,5,true,(267493/500000)⟩, ⟨6,2,true,(267189/500000)⟩, ⟨7,4,true,(267493/500000)⟩, ⟨8,6,true,(208987/500000)⟩, ⟨9,9,true,(193917/500000)⟩, ⟨10,10,true,(356487/500000)⟩, ⟨10,13,true,(356487/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  exact coordinate_bounds p hbox hs hstate25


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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppm
