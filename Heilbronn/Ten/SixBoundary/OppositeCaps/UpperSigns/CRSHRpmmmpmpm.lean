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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmmp

/-! The scalar contradiction of the CR/SH route Rpmmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmpmpm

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

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-410575635401/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((52556563267/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  let tb10 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,0,4) false) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht18 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (3,9,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb22 := (Bracket.fact (3,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (387476197/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (387476197/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-387476197/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (2,0,5,4,8) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 5 4 8 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 65, 90, 69, 24], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [91, 64, 89, 66, 10], ⟨24, true, (85997/500000)⟩⟩, ⟨.polynomial 2, [0, 44, 85, 65, 14], ⟨48, true, (67997/500000)⟩⟩, ⟨.polynomial 3, [72, 43, 68, 58, 8], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 4, [69, 46, 67, 48, 16], ⟨148, true, (170017/1000000)⟩⟩, ⟨.polynomial 5, [95, 44, 80, 70, 13], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [71, 85, 46, 97, 2, 86, 22], ⟨127, true, (117007/1000000)⟩⟩, ⟨.polynomial 7, [64, 86, 47, 94, 62, 87, 23], ⟨137, true, (38003/250000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (38003/250000)⟩, ⟨127, true, (117007/1000000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (170017/1000000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨48, true, (67997/500000)⟩, ⟨24, true, (85997/500000)⟩, ⟨123, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 80, 44, 97, 70, 81, 15], ⟨46, true, (6239/50000)⟩⟩, ⟨.polynomial 9, [65, 79, 56, 6, 62, 82, 27], ⟨469, true, (28033/250000)⟩⟩, ⟨.polynomial 10, [54, 55, 44, 65, 51, 2, 10], ⟨357, true, (717/6250)⟩⟩, ⟨.polynomial 11, [102, 51, 71, 5, 90, 76, 12], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 12, [99, 52, 1, 6, 91, 69, 13], ⟨37, true, (39951/250000)⟩⟩, ⟨.polynomial 13, [0, 8, 59, 7, 97, 53, 18], ⟨78, true, (48389/500000)⟩⟩, ⟨.polynomial 14, [47, 71, 59, 58, 65, 54, 14], ⟨357, true, (128681/1000000)⟩⟩, ⟨.polynomial 15, [78, 94, 12, 75, 103, 58, 39], ⟨578, true, (46769/500000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (46769/500000)⟩, ⟨357, true, (128681/1000000)⟩, ⟨78, true, (48389/500000)⟩, ⟨37, true, (39951/250000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨357, true, (717/6250)⟩, ⟨469, true, (28033/250000)⟩, ⟨46, true, (6239/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 89, 99, 75, 107, 54, 40], ⟨568, true, (3027/31250)⟩⟩, ⟨.polynomial 17, [86, 47, 82, 64, 16, 7, 22], ⟨269, true, (145971/1000000)⟩⟩, ⟨.polynomial 18, [6, 97, 78], ⟨25, true, (318019/1000000)⟩⟩, ⟨.polynomial 19, [104, 10, 75], ⟨34, true, (15539/50000)⟩⟩, ⟨.polynomial 20, [6, 91, 45], ⟨89, true, (141389/500000)⟩⟩, ⟨.polynomial 21, [82, 80, 4], ⟨258, true, (17679/62500)⟩⟩, ⟨.polynomial 22, [81, 4, 48], ⟨289, true, (331971/1000000)⟩⟩, ⟨.polynomial 23, [79, 70, 13], ⟨349, true, (74533/250000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (74533/250000)⟩, ⟨289, true, (331971/1000000)⟩, ⟨258, true, (17679/62500)⟩, ⟨89, true, (141389/500000)⟩, ⟨34, true, (15539/50000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨269, true, (145971/1000000)⟩, ⟨568, true, (3027/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 69, 52], ⟨139, true, (84503/250000)⟩⟩, ⟨.polynomial 25, [60, 9, 54], ⟨158, true, (139769/500000)⟩⟩, ⟨.polynomial 26, [95], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 27, [71], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 88, 107, 16, 25, 91, 70], ⟨478, true, (15483/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [51, 88, 102, 118, 50, 43], ⟨69, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 89, 103, 119, 113, 96, 72], ⟨456, true, (66993/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [53, 90, 104, 120, 25, 96, 26], ⟨146, true, (172973/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (172973/1000000)⟩, ⟨456, true, (66993/500000)⟩, ⟨69, false, (343127/500000)⟩, ⟨478, true, (15483/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (139769/500000)⟩, ⟨139, true, (84503/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [54, 91, 105, 121, 11, 9], ⟨689, true, (1552/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [52, 18, 112, 20, 51, 36], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 19, 113, 21, 109, 9, 68], ⟨179, true, (29749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 83, 108, 120, 117, 90, 6], ⟨467, true, (128039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [54, 84, 109, 121, 117, 12, 72], ⟨469, true, (156197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [54, 82, 108, 24, 120, 95, 78], ⟨457, true, (116989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [54, 0, 117, 120, 58, 44], ⟨347, false, (345327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [54, 76, 110, 121, 112, 77, 6], ⟨678, true, (93701/1000000)⟩⟩]
def state4 : List Endpoint := [⟨678, true, (93701/1000000)⟩, ⟨347, false, (345327/500000)⟩, ⟨457, true, (116989/1000000)⟩, ⟨469, true, (156197/1000000)⟩, ⟨467, true, (128039/1000000)⟩, ⟨179, true, (29749/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨689, true, (1552/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨678, true, (93701/1000000)⟩, ⟨347, false, (345327/500000)⟩, ⟨469, true, (156197/1000000)⟩, ⟨467, true, (128039/1000000)⟩, ⟨179, true, (29749/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨689, true, (1552/15625)⟩, ⟨146, true, (172973/1000000)⟩, ⟨456, true, (66993/500000)⟩, ⟨69, false, (343127/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (139769/500000)⟩, ⟨258, true, (17679/62500)⟩, ⟨89, true, (141389/500000)⟩, ⟨34, true, (15539/50000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨568, true, (3027/31250)⟩, ⟨357, true, (128681/1000000)⟩, ⟨46, true, (6239/50000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (117007/1000000)⟩, ⟨14, true, (22731/200000)⟩, ⟨48, true, (67997/500000)⟩, ⟨24, true, (85997/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 23, 25, 31, 32, 33, 34, 37, 38, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 62, 63, 64, 65, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 87, 88, 89, 90, 92, 94, 96, 97, 98, 99, 100, 103, 104, 105, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 126, 127, 128, 130, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 45, 77, 79, 87, 8, 56], ⟨457, true, (1547/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 67, 73, 76, 17, 90, 88], ⟨56, true, (304989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 68, 74, 77, 93, 90, 24], ⟨16, true, (9591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [39, 69, 75, 78, 24, 23, 58], ⟨167, true, (52349/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [14, 11, 67, 70, 31, 29], ⟨169, false, (586241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [6, 8, 67, 71, 16, 78, 26], ⟨126, true, (188433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 57, 26, 24, 98, 22, 97], ⟨27, true, (5281/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 7, 68, 69, 99, 0, 97], ⟨26, true, (66837/500000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (66837/500000)⟩, ⟨27, true, (5281/40000)⟩, ⟨126, true, (188433/1000000)⟩, ⟨169, false, (586241/1000000)⟩, ⟨167, true, (52349/500000)⟩, ⟨16, true, (9591/100000)⟩, ⟨56, true, (304989/1000000)⟩, ⟨457, true, (1547/12500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [34, 59, 63, 7, 32, 24, 99], ⟨27, true, (142121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 60, 64, 8, 24, 98, 97], ⟨37, true, (181737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 61, 65, 9, 29, 8, 7], ⟨67, true, (33589/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [37, 62, 66, 10, 40, 21], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [37, 16, 65, 67, 35, 93, 26], ⟨78, true, (16569/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 17, 66, 68, 67, 60, 19], ⟨678, true, (47011/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 59, 18, 10, 72, 22, 70], ⟨457, true, (65413/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 60, 19, 11, 27, 32, 63], ⟨578, true, (7711/62500)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (7711/62500)⟩, ⟨457, true, (65413/500000)⟩, ⟨678, true, (47011/500000)⟩, ⟨78, true, (16569/125000)⟩, ⟨347, false, (36313/62500)⟩, ⟨67, true, (33589/250000)⟩, ⟨37, true, (181737/1000000)⟩, ⟨27, true, (142121/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 28, [87, 57], ⟨48, true, (192177/1000000)⟩⟩, ⟨.polynomial 29, [8, 101, 87], ⟨25, true, (328121/1000000)⟩⟩, ⟨.polynomial 30, [10, 96, 87], ⟨28, true, (159837/500000)⟩⟩, ⟨.polynomial 31, [9, 96, 78], ⟨39, true, (367737/1000000)⟩⟩, ⟨.polynomial 32, [106, 104, 5], ⟨45, true, (158413/500000)⟩⟩, ⟨.polynomial 33, [105, 8, 5], ⟨58, true, (5452/15625)⟩⟩, ⟨.polynomial 34, [11, 99, 67], ⟨69, true, (80089/250000)⟩⟩, ⟨.polynomial 35, [17, 92, 70], ⟨128, true, (374433/1000000)⟩⟩]
def state7 : List Endpoint := [⟨128, true, (374433/1000000)⟩, ⟨69, true, (80089/250000)⟩, ⟨58, true, (5452/15625)⟩, ⟨45, true, (158413/500000)⟩, ⟨39, true, (367737/1000000)⟩, ⟨28, true, (159837/500000)⟩, ⟨25, true, (328121/1000000)⟩, ⟨48, true, (192177/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨128, true, (374433/1000000)⟩, ⟨69, true, (80089/250000)⟩, ⟨58, true, (5452/15625)⟩, ⟨45, true, (158413/500000)⟩, ⟨39, true, (367737/1000000)⟩, ⟨28, true, (159837/500000)⟩, ⟨25, true, (328121/1000000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨457, true, (65413/500000)⟩, ⟨678, true, (47011/500000)⟩, ⟨78, true, (16569/125000)⟩, ⟨347, false, (36313/62500)⟩, ⟨67, true, (33589/250000)⟩, ⟨27, true, (142121/1000000)⟩, ⟨26, true, (66837/500000)⟩, ⟨167, true, (52349/500000)⟩, ⟨469, true, (156197/1000000)⟩, ⟨467, true, (128039/1000000)⟩, ⟨179, true, (29749/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨689, true, (1552/15625)⟩, ⟨69, false, (343127/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨258, true, (17679/62500)⟩, ⟨137, true, (38003/250000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 20, 26, 27, 28, 29, 30, 33, 34, 35, 37, 44, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 113, 115, 116] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [64, 61, 17], ⟨347, true, (314039/1000000)⟩⟩, ⟨.polynomial 37, [65, 60, 17], ⟨349, true, (342197/1000000)⟩⟩, ⟨.polynomial 38, [27, 60, 20], ⟨139, true, (45501/125000)⟩⟩, ⟨.polynomial 39, [64, 63, 12], ⟨378, true, (140011/500000)⟩⟩, ⟨.polynomial 40, [64, 63, 24], ⟨389, true, (17833/62500)⟩⟩, ⟨.polynomial 41, [13, 60, 56], ⟨145, true, (158413/500000)⟩⟩, ⟨.polynomial 42, [61, 59, 24], ⟨149, true, (76249/250000)⟩⟩, ⟨.polynomial 43, [22, 25, 52], ⟨169, true, (158347/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (158347/500000)⟩, ⟨149, true, (76249/250000)⟩, ⟨145, true, (158413/500000)⟩, ⟨389, true, (17833/62500)⟩, ⟨378, true, (140011/500000)⟩, ⟨139, true, (45501/125000)⟩, ⟨349, true, (342197/1000000)⟩, ⟨347, true, (314039/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [54, 26, 52], ⟨189, true, (76249/250000)⟩⟩, ⟨.polynomial 1, [92, 78, 14, 80, 41], ⟨24, true, (192561/1000000)⟩⟩, ⟨.polynomial 45, [84, 7, 33, 8, 32], ⟨239, true, (136637/500000)⟩⟩, ⟨.polynomial 46, [85, 5, 82, 77, 33], ⟨245, true, (195301/1000000)⟩⟩, ⟨.polynomial 3, [86, 67, 83, 11, 34], ⟨247, true, (220847/1000000)⟩⟩, ⟨.polynomial 47, [87, 6, 84, 11, 35], ⟨249, true, (319457/1000000)⟩⟩, ⟨.polynomial 4, [85, 71, 83, 8, 49], ⟨148, true, (5791/31250)⟩⟩, ⟨.polynomial 48, [98, 12, 92, 38, 46], ⟨13, true, (51947/500000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (51947/500000)⟩, ⟨148, true, (5791/31250)⟩, ⟨249, true, (319457/1000000)⟩, ⟨247, true, (220847/1000000)⟩, ⟨245, true, (195301/1000000)⟩, ⟨239, true, (136637/500000)⟩, ⟨24, true, (192561/1000000)⟩, ⟨189, true, (76249/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [99, 9, 93, 87, 47], ⟨14, true, (23571/200000)⟩⟩, ⟨.polynomial 49, [100, 8, 94, 17, 48], ⟨18, true, (109779/1000000)⟩⟩, ⟨.polynomial 50, [16, 68, 15, 74, 44], ⟨359, true, (22821/200000)⟩⟩, ⟨.polynomial 6, [90, 99, 74, 25, 6, 100, 57], ⟨127, true, (26239/200000)⟩⟩, ⟨.polynomial 7, [85, 100, 75, 102, 19, 101, 58], ⟨137, true, (31347/200000)⟩⟩, ⟨.polynomial 51, [20, 100, 79, 24, 19, 101, 61], ⟨479, true, (51623/500000)⟩⟩, ⟨.polynomial 52, [18, 101, 17, 102, 80, 24, 62], ⟨789, true, (97009/1000000)⟩⟩, ⟨.polynomial 8, [92, 24, 75, 37, 9, 99, 53], ⟨46, true, (37513/250000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (37513/250000)⟩, ⟨789, true, (97009/1000000)⟩, ⟨479, true, (51623/500000)⟩, ⟨137, true, (31347/200000)⟩, ⟨127, true, (26239/200000)⟩, ⟨359, true, (22821/200000)⟩, ⟨18, true, (109779/1000000)⟩, ⟨14, true, (23571/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [83, 29, 25, 96, 28, 91, 54], ⟨36, true, (6683/62500)⟩⟩, ⟨.polynomial 54, [17, 97, 84, 25, 22, 92, 55], ⟨136, true, (55977/500000)⟩⟩, ⟨.polynomial 55, [9, 84, 81, 30, 104, 24, 54], ⟨47, true, (111571/1000000)⟩⟩, ⟨.polynomial 14, [76, 92, 85, 21, 8, 82, 53], ⟨357, true, (138203/1000000)⟩⟩, ⟨.polynomial 15, [97, 108, 35, 96, 33, 36, 71], ⟨578, true, (124117/1000000)⟩⟩, ⟨.polynomial 56, [86, 9, 53, 84, 98, 80, 64], ⟨178, true, (23353/250000)⟩⟩, ⟨.polynomial 16, [18, 106, 33, 97, 36, 84, 73], ⟨568, true, (453/4000)⟩⟩, ⟨.polynomial 57, [24, 91, 28, 85, 29, 78, 53], ⟨689, true, (2038/15625)⟩⟩]
def state11 : List Endpoint := [⟨689, true, (2038/15625)⟩, ⟨568, true, (453/4000)⟩, ⟨178, true, (23353/250000)⟩, ⟨578, true, (124117/1000000)⟩, ⟨357, true, (138203/1000000)⟩, ⟨47, true, (111571/1000000)⟩, ⟨136, true, (55977/500000)⟩, ⟨36, true, (6683/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [106, 24, 103, 91, 55, 48, 54], ⟨269, true, (47547/200000)⟩⟩, ⟨.polynomial 19, [8, 9, 97], ⟨34, true, (17499/50000)⟩⟩, ⟨.polynomial 58, [7, 114, 42], ⟨45, true, (335397/1000000)⟩⟩, ⟨.polynomial 59, [8, 110, 13], ⟨49, true, (307817/1000000)⟩⟩, ⟨.polynomial 60, [116, 46, 7], ⟨58, true, (349669/1000000)⟩⟩, ⟨.polynomial 22, [104, 4, 5], ⟨289, true, (461167/1000000)⟩⟩, ⟨.polynomial 61, [98, 97, 6], ⟨389, true, (19777/62500)⟩⟩, ⟨.polynomial 62, [94, 17, 57], ⟨149, true, (157621/500000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (157621/500000)⟩, ⟨389, true, (19777/62500)⟩, ⟨289, true, (461167/1000000)⟩, ⟨58, true, (349669/1000000)⟩, ⟨49, true, (307817/1000000)⟩, ⟨45, true, (335397/1000000)⟩, ⟨34, true, (17499/50000)⟩, ⟨269, true, (47547/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [91, 11, 10], ⟨158, true, (310529/1000000)⟩⟩, ⟨.polynomial 63, [11, 59, 18], ⟨189, true, (309417/1000000)⟩⟩, ⟨.polynomial 27, [36], ⟨134, false, (341587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 111, 123, 56, 50, 112, 100], ⟨478, true, (32859/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 111, 120, 58, 9, 32, 101], ⟨456, true, (74347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 112, 121, 59, 28, 116, 30], ⟨146, true, (91527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 106, 122, 21, 19, 45, 2], ⟨467, true, (5919/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [86, 107, 123, 22, 11, 45, 99], ⟨469, true, (167973/1000000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (167973/1000000)⟩, ⟨467, true, (5919/40000)⟩, ⟨146, true, (91527/500000)⟩, ⟨456, true, (74347/500000)⟩, ⟨478, true, (32859/250000)⟩, ⟨134, false, (341587/500000)⟩, ⟨189, true, (309417/1000000)⟩, ⟨158, true, (310529/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨469, true, (167973/1000000)⟩, ⟨467, true, (5919/40000)⟩, ⟨146, true, (91527/500000)⟩, ⟨456, true, (74347/500000)⟩, ⟨478, true, (32859/250000)⟩, ⟨134, false, (341587/500000)⟩, ⟨189, true, (309417/1000000)⟩, ⟨158, true, (310529/1000000)⟩, ⟨149, true, (157621/500000)⟩, ⟨389, true, (19777/62500)⟩, ⟨289, true, (461167/1000000)⟩, ⟨58, true, (349669/1000000)⟩, ⟨45, true, (335397/1000000)⟩, ⟨34, true, (17499/50000)⟩, ⟨689, true, (2038/15625)⟩, ⟨568, true, (453/4000)⟩, ⟨178, true, (23353/250000)⟩, ⟨357, true, (138203/1000000)⟩, ⟨47, true, (111571/1000000)⟩, ⟨136, true, (55977/500000)⟩, ⟨46, true, (37513/250000)⟩, ⟨479, true, (51623/500000)⟩, ⟨137, true, (31347/200000)⟩, ⟨127, true, (26239/200000)⟩, ⟨18, true, (109779/1000000)⟩, ⟨14, true, (23571/200000)⟩, ⟨13, true, (51947/500000)⟩, ⟨239, true, (136637/500000)⟩, ⟨24, true, (192561/1000000)⟩, ⟨145, true, (158413/500000)⟩, ⟨349, true, (342197/1000000)⟩, ⟨39, true, (367737/1000000)⟩, ⟨28, true, (159837/500000)⟩, ⟨25, true, (328121/1000000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨457, true, (65413/500000)⟩, ⟨347, false, (36313/62500)⟩, ⟨67, true, (33589/250000)⟩, ⟨27, true, (142121/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 30, 31, 32, 37, 38, 42, 46, 52, 53, 54, 55, 56, 59, 60, 61, 67, 69, 71, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [53, 35, 91, 18, 88, 8, 62], ⟨179, true, (61477/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [53, 22, 87, 19, 88, 66, 15], ⟨678, true, (3919/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [42, 60, 88, 39, 14, 5, 69], ⟨457, true, (33349/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 78, 84, 87, 36, 96, 15], ⟨56, true, (68543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [55, 79, 85, 88, 27, 26, 70], ⟨167, true, (107363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 7, 24, 80, 49, 47], ⟨169, false, (577321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [42, 7, 78, 81, 32, 31, 95], ⟨16, true, (99753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 8, 79, 82, 48, 89, 30], ⟨126, true, (107887/500000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (107887/500000)⟩, ⟨16, true, (99753/1000000)⟩, ⟨169, false, (577321/1000000)⟩, ⟨167, true, (107363/1000000)⟩, ⟨56, true, (68543/200000)⟩, ⟨457, true, (33349/250000)⟩, ⟨678, true, (3919/40000)⟩, ⟨179, true, (61477/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,9, false⟩, [52, 7, 77, 30, 38, 16], ⟨479, true, (51733/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [53, 8, 78, 31, 18, 15], ⟨789, true, (9809/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [49, 8, 81, 82, 105, 48, 42], ⟨26, true, (142851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [54, 74, 77, 8, 39, 44, 105], ⟨27, true, (36769/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 75, 78, 9, 32, 8, 5], ⟨67, true, (2299/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 76, 79, 10, 47, 24, 37], ⟨78, true, (40463/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [57, 77, 80, 11, 59, 19], ⟨347, false, (277703/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 14, 6, 81, 28, 41, 46], ⟨37, true, (49773/250000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (49773/250000)⟩, ⟨347, false, (277703/500000)⟩, ⟨78, true, (40463/250000)⟩, ⟨67, true, (2299/15625)⟩, ⟨27, true, (36769/250000)⟩, ⟨26, true, (142851/1000000)⟩, ⟨789, true, (9809/100000)⟩, ⟨479, true, (51733/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [58, 15, 7, 82, 101, 57, 43], ⟨237, true, (137763/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 16, 8, 83, 82, 76, 31], ⟨678, true, (12381/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 76, 17, 13, 47, 21, 85], ⟨457, true, (140917/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [13, 77, 18, 14, 26, 34, 79], ⟨578, true, (66177/500000)⟩⟩, ⟨.polynomial 64, [52, 69], ⟨24, true, (41121/200000)⟩⟩, ⟨.polynomial 29, [9, 112, 100], ⟨25, true, (83269/250000)⟩⟩, ⟨.polynomial 30, [11, 109, 100], ⟨28, true, (328851/1000000)⟩⟩, ⟨.polynomial 65, [7, 114, 40], ⟨35, true, (86059/200000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (86059/200000)⟩, ⟨28, true, (328851/1000000)⟩, ⟨25, true, (83269/250000)⟩, ⟨24, true, (41121/200000)⟩, ⟨578, true, (66177/500000)⟩, ⟨457, true, (140917/1000000)⟩, ⟨678, true, (12381/125000)⟩, ⟨237, true, (137763/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨35, true, (86059/200000)⟩, ⟨28, true, (328851/1000000)⟩, ⟨25, true, (83269/250000)⟩, ⟨24, true, (41121/200000)⟩, ⟨578, true, (66177/500000)⟩, ⟨457, true, (140917/1000000)⟩, ⟨678, true, (12381/125000)⟩, ⟨237, true, (137763/500000)⟩, ⟨37, true, (49773/250000)⟩, ⟨347, false, (277703/500000)⟩, ⟨78, true, (40463/250000)⟩, ⟨67, true, (2299/15625)⟩, ⟨27, true, (36769/250000)⟩, ⟨26, true, (142851/1000000)⟩, ⟨789, true, (9809/100000)⟩, ⟨479, true, (51733/500000)⟩, ⟨126, true, (107887/500000)⟩, ⟨167, true, (107363/1000000)⟩, ⟨179, true, (61477/500000)⟩, ⟨469, true, (167973/1000000)⟩, ⟨467, true, (5919/40000)⟩, ⟨456, true, (74347/500000)⟩, ⟨478, true, (32859/250000)⟩, ⟨134, false, (341587/500000)⟩, ⟨389, true, (19777/62500)⟩, ⟨289, true, (461167/1000000)⟩, ⟨178, true, (23353/250000)⟩, ⟨47, true, (111571/1000000)⟩, ⟨137, true, (31347/200000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 23, 24, 25, 27, 28, 29, 33, 34, 40, 42, 46, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [8, 77, 60], ⟨39, true, (96273/250000)⟩⟩, ⟨.polynomial 32, [28, 83, 6], ⟨45, true, (21593/62500)⟩⟩, ⟨.polynomial 33, [84, 12, 6], ⟨58, true, (193603/500000)⟩⟩, ⟨.polynomial 34, [14, 80, 52], ⟨69, true, (20821/62500)⟩⟩, ⟨.polynomial 35, [20, 73, 54], ⟨128, true, (200887/500000)⟩⟩, ⟨.polynomial 36, [71, 68, 25], ⟨347, true, (13359/40000)⟩⟩, ⟨.polynomial 37, [72, 67, 25], ⟨349, true, (353973/1000000)⟩⟩, ⟨.polynomial 38, [35, 67, 25], ⟨139, true, (372689/1000000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (372689/1000000)⟩, ⟨349, true, (353973/1000000)⟩, ⟨347, true, (13359/40000)⟩, ⟨128, true, (200887/500000)⟩, ⟨69, true, (20821/62500)⟩, ⟨58, true, (193603/500000)⟩, ⟨45, true, (21593/62500)⟩, ⟨39, true, (96273/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [71, 70, 14], ⟨378, true, (35631/125000)⟩⟩, ⟨.polynomial 41, [14, 66, 63], ⟨145, true, (326917/1000000)⟩⟩, ⟨.polynomial 42, [67, 25, 28], ⟨149, true, (15971/50000)⟩⟩, ⟨.polynomial 43, [28, 29, 60], ⟨169, true, (323317/1000000)⟩⟩, ⟨.polynomial 44, [38, 30, 26], ⟨189, true, (39307/125000)⟩⟩, ⟨.polynomial 45, [89, 5, 45, 6, 36], ⟨239, true, (296759/1000000)⟩⟩, ⟨.polynomial 46, [90, 4, 87, 82, 37], ⟨245, true, (52559/250000)⟩⟩, ⟨.polynomial 3, [91, 72, 88, 9, 38], ⟨247, true, (12273/50000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (12273/50000)⟩, ⟨245, true, (52559/250000)⟩, ⟨239, true, (296759/1000000)⟩, ⟨189, true, (39307/125000)⟩, ⟨169, true, (323317/1000000)⟩, ⟨149, true, (15971/50000)⟩, ⟨145, true, (326917/1000000)⟩, ⟨378, true, (35631/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [92, 5, 89, 9, 39], ⟨249, true, (350351/1000000)⟩⟩, ⟨.polynomial 4, [90, 76, 88, 7, 58], ⟨148, true, (11837/62500)⟩⟩, ⟨.polynomial 48, [102, 10, 97, 50, 56], ⟨13, true, (105297/1000000)⟩⟩, ⟨.polynomial 5, [103, 8, 98, 92, 57], ⟨14, true, (60093/500000)⟩⟩, ⟨.polynomial 49, [104, 7, 99, 15, 58], ⟨18, true, (4629/40000)⟩⟩, ⟨.polynomial 6, [94, 103, 78, 23, 5, 104, 65], ⟨127, true, (6759/50000)⟩⟩, ⟨.polynomial 7, [89, 104, 79, 22, 16, 105, 66], ⟨137, true, (80107/500000)⟩⟩, ⟨.polynomial 51, [17, 104, 83, 21, 16, 105, 69], ⟨479, true, (27413/250000)⟩⟩]
def state19 : List Endpoint := [⟨479, true, (27413/250000)⟩, ⟨137, true, (80107/500000)⟩, ⟨127, true, (6759/50000)⟩, ⟨18, true, (4629/40000)⟩, ⟨14, true, (60093/500000)⟩, ⟨13, true, (105297/1000000)⟩, ⟨148, true, (11837/62500)⟩, ⟨249, true, (350351/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [15, 105, 48, 106, 84, 21, 70], ⟨789, true, (13113/125000)⟩⟩, ⟨.polynomial 8, [96, 21, 80, 38, 8, 103, 62], ⟨46, true, (39593/250000)⟩⟩, ⟨.polynomial 53, [87, 27, 22, 100, 25, 95, 63], ⟨36, true, (111099/1000000)⟩⟩, ⟨.polynomial 54, [15, 101, 88, 22, 19, 96, 64], ⟨136, true, (116479/1000000)⟩⟩, ⟨.polynomial 66, [13, 0, 49, 60, 100, 92, 51], ⟨256, true, (30869/200000)⟩⟩, ⟨.polynomial 67, [98, 37, 107, 36, 30, 92, 59], ⟨26, true, (14523/100000)⟩⟩, ⟨.polynomial 55, [10, 90, 87, 29, 110, 23, 65], ⟨47, true, (28953/250000)⟩⟩, ⟨.polynomial 68, [102, 49, 86, 9, 56, 88, 70], ⟨178, true, (102413/1000000)⟩⟩]
def state20 : List Endpoint := [⟨178, true, (102413/1000000)⟩, ⟨47, true, (28953/250000)⟩, ⟨26, true, (14523/100000)⟩, ⟨256, true, (30869/200000)⟩, ⟨136, true, (116479/1000000)⟩, ⟨36, true, (111099/1000000)⟩, ⟨46, true, (39593/250000)⟩, ⟨789, true, (13113/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [17, 110, 30, 101, 34, 88, 80], ⟨568, true, (59897/500000)⟩⟩, ⟨.polynomial 57, [22, 95, 25, 89, 26, 83, 56], ⟨689, true, (71201/500000)⟩⟩, ⟨.polynomial 17, [110, 22, 107, 95, 66, 53, 57], ⟨269, true, (64603/250000)⟩⟩, ⟨.polynomial 69, [5, 113, 104], ⟨28, true, (33123/100000)⟩⟩, ⟨.polynomial 19, [9, 10, 102], ⟨34, true, (362471/1000000)⟩⟩, ⟨.polynomial 58, [6, 119, 42], ⟨45, true, (349729/1000000)⟩⟩, ⟨.polynomial 59, [7, 115, 14], ⟨49, true, (4976/15625)⟩⟩, ⟨.polynomial 21, [10, 108, 6], ⟨258, true, (367139/1000000)⟩⟩]
def state21 : List Endpoint := [⟨258, true, (367139/1000000)⟩, ⟨49, true, (4976/15625)⟩, ⟨45, true, (349729/1000000)⟩, ⟨34, true, (362471/1000000)⟩, ⟨28, true, (33123/100000)⟩, ⟨269, true, (64603/250000)⟩, ⟨689, true, (71201/500000)⟩, ⟨568, true, (59897/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨258, true, (367139/1000000)⟩, ⟨49, true, (4976/15625)⟩, ⟨45, true, (349729/1000000)⟩, ⟨34, true, (362471/1000000)⟩, ⟨28, true, (33123/100000)⟩, ⟨269, true, (64603/250000)⟩, ⟨689, true, (71201/500000)⟩, ⟨178, true, (102413/1000000)⟩, ⟨47, true, (28953/250000)⟩, ⟨26, true, (14523/100000)⟩, ⟨256, true, (30869/200000)⟩, ⟨136, true, (116479/1000000)⟩, ⟨36, true, (111099/1000000)⟩, ⟨46, true, (39593/250000)⟩, ⟨789, true, (13113/125000)⟩, ⟨479, true, (27413/250000)⟩, ⟨137, true, (80107/500000)⟩, ⟨127, true, (6759/50000)⟩, ⟨18, true, (4629/40000)⟩, ⟨14, true, (60093/500000)⟩, ⟨13, true, (105297/1000000)⟩, ⟨148, true, (11837/62500)⟩, ⟨245, true, (52559/250000)⟩, ⟨239, true, (296759/1000000)⟩, ⟨145, true, (326917/1000000)⟩, ⟨349, true, (353973/1000000)⟩, ⟨347, true, (13359/40000)⟩, ⟨69, true, (20821/62500)⟩, ⟨58, true, (193603/500000)⟩, ⟨39, true, (96273/250000)⟩, ⟨25, true, (83269/250000)⟩, ⟨24, true, (41121/200000)⟩, ⟨578, true, (66177/500000)⟩, ⟨457, true, (140917/1000000)⟩, ⟨347, false, (277703/500000)⟩, ⟨27, true, (36769/250000)⟩, ⟨179, true, (61477/500000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 30, 33, 34, 36, 37, 39, 42, 43, 44, 45, 49, 52, 58, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [76, 5, 6], ⟨289, true, (246907/500000)⟩⟩, ⟨.polynomial 61, [71, 70, 7], ⟨389, true, (164201/500000)⟩⟩, ⟨.polynomial 62, [67, 17, 38], ⟨149, true, (162803/500000)⟩⟩, ⟨.polynomial 25, [65, 35, 10], ⟨158, true, (327767/1000000)⟩⟩, ⟨.polynomial 70, [30, 49], ⟨357, true, (73033/500000)⟩⟩, ⟨.polynomial 27, [29], ⟨134, false, (673083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 82, 91, 15, 8, 28, 73], ⟨456, true, (153423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 83, 92, 16, 26, 87, 28], ⟨146, true, (46701/250000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (46701/250000)⟩, ⟨456, true, (153423/1000000)⟩, ⟨134, false, (673083/1000000)⟩, ⟨357, true, (73033/500000)⟩, ⟨158, true, (327767/1000000)⟩, ⟨149, true, (162803/500000)⟩, ⟨389, true, (164201/500000)⟩, ⟨289, true, (246907/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 84, 93, 17, 36, 8], ⟨568, true, (121883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 79, 94, 21, 17, 35, 46], ⟨467, true, (154077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [64, 80, 95, 22, 11, 35, 73], ⟨469, true, (42899/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 44, 100, 19, 97, 8, 72], ⟨179, true, (124351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [64, 27, 96, 20, 97, 76, 18], ⟨678, true, (12477/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [64, 87, 92, 95, 30, 29, 78], ⟨167, true, (54207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 6, 25, 88, 58, 56], ⟨169, false, (574863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 5, 86, 89, 35, 34, 102], ⟨16, true, (100963/1000000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (100963/1000000)⟩, ⟨169, false, (574863/1000000)⟩, ⟨167, true, (54207/500000)⟩, ⟨678, true, (12477/125000)⟩, ⟨179, true, (124351/1000000)⟩, ⟨469, true, (42899/250000)⟩, ⟨467, true, (154077/1000000)⟩, ⟨568, true, (121883/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [50, 6, 87, 90, 57, 96, 33], ⟨126, true, (223509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [51, 7, 88, 91, 11, 82], ⟨146, false, (216051/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [57, 5, 88, 89, 110, 53, 22], ⟨26, true, (29167/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [62, 81, 84, 52, 50, 49, 110], ⟨27, true, (4687/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [63, 82, 85, 53, 58, 48, 38], ⟨78, true, (85971/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [64, 83, 86, 54, 66, 15], ⟨347, false, (17143/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [64, 10, 37, 87, 25, 42, 51], ⟨37, true, (41213/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [65, 11, 38, 88, 36, 7, 50], ⟨67, true, (150879/1000000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (150879/1000000)⟩, ⟨37, true, (41213/200000)⟩, ⟨347, false, (17143/31250)⟩, ⟨78, true, (85971/500000)⟩, ⟨27, true, (4687/31250)⟩, ⟨26, true, (29167/200000)⟩, ⟨146, false, (216051/500000)⟩, ⟨126, true, (223509/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨67, true, (150879/1000000)⟩, ⟨37, true, (41213/200000)⟩, ⟨347, false, (17143/31250)⟩, ⟨78, true, (85971/500000)⟩, ⟨27, true, (4687/31250)⟩, ⟨26, true, (29167/200000)⟩, ⟨146, false, (216051/500000)⟩, ⟨126, true, (223509/1000000)⟩, ⟨169, false, (574863/1000000)⟩, ⟨167, true, (54207/500000)⟩, ⟨179, true, (124351/1000000)⟩, ⟨469, true, (42899/250000)⟩, ⟨467, true, (154077/1000000)⟩, ⟨568, true, (121883/1000000)⟩, ⟨456, true, (153423/1000000)⟩, ⟨134, false, (673083/1000000)⟩, ⟨357, true, (73033/500000)⟩, ⟨158, true, (327767/1000000)⟩, ⟨389, true, (164201/500000)⟩, ⟨289, true, (246907/500000)⟩, ⟨28, true, (33123/100000)⟩, ⟨689, true, (71201/500000)⟩, ⟨178, true, (102413/1000000)⟩, ⟨47, true, (28953/250000)⟩, ⟨256, true, (30869/200000)⟩, ⟨789, true, (13113/125000)⟩, ⟨479, true, (27413/250000)⟩, ⟨137, true, (80107/500000)⟩, ⟨239, true, (296759/1000000)⟩, ⟨145, true, (326917/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 28, 30, 31, 32, 34, 38, 39, 40, 47, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [35, 10, 26, 57, 74, 34, 28], ⟨237, true, (281869/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [36, 11, 27, 58, 57, 51, 22], ⟨678, true, (50491/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 51, 12, 11, 31, 16, 60], ⟨457, true, (17989/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 52, 13, 12, 20, 16, 54], ⟨578, true, (137227/1000000)⟩⟩, ⟨.polynomial 64, [24, 46], ⟨24, true, (213037/1000000)⟩⟩, ⟨.polynomial 29, [9, 85, 74], ⟨25, true, (20999/62500)⟩⟩, ⟨.polynomial 30, [11, 82, 74], ⟨28, true, (66367/200000)⟩⟩, ⟨.polynomial 65, [8, 87, 23], ⟨35, true, (445131/1000000)⟩⟩]
def state25 : List Endpoint := [⟨35, true, (445131/1000000)⟩, ⟨28, true, (66367/200000)⟩, ⟨25, true, (20999/62500)⟩, ⟨24, true, (213037/1000000)⟩, ⟨578, true, (137227/1000000)⟩, ⟨457, true, (17989/125000)⟩, ⟨678, true, (50491/500000)⟩, ⟨237, true, (281869/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [9, 83, 68], ⟨39, true, (78413/200000)⟩⟩, ⟨.polynomial 32, [32, 89, 6], ⟨45, true, (88181/250000)⟩⟩, ⟨.polynomial 33, [90, 13, 6], ⟨58, true, (402169/1000000)⟩⟩, ⟨.polynomial 34, [11, 86, 60], ⟨69, true, (336879/1000000)⟩⟩, ⟨.polynomial 71, [36, 80, 25], ⟨258, true, (92307/250000)⟩⟩, ⟨.polynomial 35, [20, 81, 63], ⟨128, true, (409509/1000000)⟩⟩, ⟨.polynomial 36, [80, 77, 26], ⟨347, true, (340077/1000000)⟩⟩, ⟨.polynomial 37, [81, 76, 26], ⟨349, true, (89399/250000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (89399/250000)⟩, ⟨347, true, (340077/1000000)⟩, ⟨128, true, (409509/1000000)⟩, ⟨258, true, (92307/250000)⟩, ⟨69, true, (336879/1000000)⟩, ⟨58, true, (402169/1000000)⟩, ⟨45, true, (88181/250000)⟩, ⟨39, true, (78413/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 38, [43, 76, 26], ⟨139, true, (75513/200000)⟩⟩, ⟨.polynomial 39, [80, 79, 15], ⟨378, true, (143491/500000)⟩⟩, ⟨.polynomial 41, [15, 75, 72], ⟨145, true, (41239/125000)⟩⟩, ⟨.polynomial 42, [76, 45, 29], ⟨149, true, (327003/1000000)⟩⟩, ⟨.polynomial 43, [29, 30, 69], ⟨169, true, (65153/200000)⟩⟩, ⟨.polynomial 44, [43, 31, 46], ⟨189, true, (82917/250000)⟩⟩, ⟨.polynomial 45, [96, 5, 56, 6, 37], ⟨239, true, (304731/1000000)⟩⟩, ⟨.polynomial 72, [97, 86, 22, 89, 25], ⟨236, true, (23771/250000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (23771/250000)⟩, ⟨239, true, (304731/1000000)⟩, ⟨189, true, (82917/250000)⟩, ⟨169, true, (65153/200000)⟩, ⟨149, true, (327003/1000000)⟩, ⟨145, true, (41239/125000)⟩, ⟨378, true, (143491/500000)⟩, ⟨139, true, (75513/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 3, [98, 81, 96, 9, 39], ⟨247, true, (252987/1000000)⟩⟩, ⟨.polynomial 47, [99, 5, 97, 9, 40], ⟨249, true, (361031/1000000)⟩⟩, ⟨.polynomial 73, [98, 40, 97, 7, 32], ⟨245, true, (2217/10000)⟩⟩, ⟨.polynomial 4, [99, 86, 97, 8, 70], ⟨148, true, (190603/1000000)⟩⟩, ⟨.polynomial 48, [110, 11, 105, 62, 68], ⟨13, true, (26521/250000)⟩⟩, ⟨.polynomial 5, [111, 9, 106, 101, 69], ⟨14, true, (121411/1000000)⟩⟩, ⟨.polynomial 49, [112, 8, 107, 16, 70], ⟨18, true, (29939/250000)⟩⟩, ⟨.polynomial 74, [20, 99, 107, 18, 79], ⟨568, true, (62319/500000)⟩⟩]
def state28 : List Endpoint := [⟨568, true, (62319/500000)⟩, ⟨18, true, (29939/250000)⟩, ⟨14, true, (121411/1000000)⟩, ⟨13, true, (26521/250000)⟩, ⟨148, true, (190603/1000000)⟩, ⟨245, true, (2217/10000)⟩, ⟨249, true, (361031/1000000)⟩, ⟨247, true, (252987/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [104, 112, 89, 26, 7, 113, 77], ⟨127, true, (136587/1000000)⟩⟩, ⟨.polynomial 7, [100, 113, 90, 25, 18, 114, 78], ⟨137, true, (40759/250000)⟩⟩, ⟨.polynomial 51, [19, 113, 94, 24, 18, 114, 81], ⟨479, true, (111451/1000000)⟩⟩, ⟨.polynomial 52, [17, 114, 53, 115, 95, 24, 82], ⟨789, true, (53983/500000)⟩⟩, ⟨.polynomial 8, [106, 24, 91, 41, 10, 112, 75], ⟨46, true, (161013/1000000)⟩⟩, ⟨.polynomial 53, [98, 30, 25, 110, 28, 105, 76], ⟨36, true, (112553/1000000)⟩⟩, ⟨.polynomial 54, [17, 111, 99, 24, 21, 106, 77], ⟨136, true, (118077/1000000)⟩⟩, ⟨.polynomial 66, [12, 0, 53, 73, 110, 103, 54], ⟨256, true, (161129/1000000)⟩⟩]
def state29 : List Endpoint := [⟨256, true, (161129/1000000)⟩, ⟨136, true, (118077/1000000)⟩, ⟨36, true, (112553/1000000)⟩, ⟨46, true, (161013/1000000)⟩, ⟨789, true, (53983/500000)⟩, ⟨479, true, (111451/1000000)⟩, ⟨137, true, (40759/250000)⟩, ⟨127, true, (136587/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨256, true, (161129/1000000)⟩, ⟨136, true, (118077/1000000)⟩, ⟨36, true, (112553/1000000)⟩, ⟨46, true, (161013/1000000)⟩, ⟨789, true, (53983/500000)⟩, ⟨479, true, (111451/1000000)⟩, ⟨137, true, (40759/250000)⟩, ⟨127, true, (136587/1000000)⟩, ⟨568, true, (62319/500000)⟩, ⟨18, true, (29939/250000)⟩, ⟨14, true, (121411/1000000)⟩, ⟨13, true, (26521/250000)⟩, ⟨148, true, (190603/1000000)⟩, ⟨245, true, (2217/10000)⟩, ⟨249, true, (361031/1000000)⟩, ⟨236, true, (23771/250000)⟩, ⟨239, true, (304731/1000000)⟩, ⟨169, true, (65153/200000)⟩, ⟨149, true, (327003/1000000)⟩, ⟨145, true, (41239/125000)⟩, ⟨139, true, (75513/200000)⟩, ⟨349, true, (89399/250000)⟩, ⟨347, true, (340077/1000000)⟩, ⟨69, true, (336879/1000000)⟩, ⟨58, true, (402169/1000000)⟩, ⟨39, true, (78413/200000)⟩, ⟨28, true, (66367/200000)⟩, ⟨25, true, (20999/62500)⟩, ⟨24, true, (213037/1000000)⟩, ⟨578, true, (137227/1000000)⟩, ⟨457, true, (17989/125000)⟩, ⟨237, true, (281869/1000000)⟩, ⟨37, true, (41213/200000)⟩, ⟨347, false, (17143/31250)⟩, ⟨179, true, (124351/1000000)⟩, ⟨469, true, (42899/250000)⟩, ⟨134, false, (673083/1000000)⟩, ⟨289, true, (246907/500000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 24, 25, 28, 29, 31, 33, 34, 35, 36, 37, 39, 41, 42, 50, 51, 55, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 67, [76, 32, 84, 31, 26, 71, 40], ⟨26, true, (9261/62500)⟩⟩, ⟨.polynomial 55, [11, 69, 66, 26, 87, 22, 46], ⟨47, true, (23481/200000)⟩⟩, ⟨.polynomial 68, [80, 36, 65, 9, 39, 67, 51], ⟨178, true, (106471/1000000)⟩⟩, ⟨.polynomial 57, [21, 73, 23, 67, 24, 61, 39], ⟨689, true, (146759/1000000)⟩⟩, ⟨.polynomial 17, [86, 21, 84, 73, 46, 39, 40], ⟨269, true, (264803/1000000)⟩⟩, ⟨.polynomial 69, [4, 89, 81], ⟨28, true, (10443/31250)⟩⟩, ⟨.polynomial 19, [8, 9, 80], ⟨34, true, (183283/500000)⟩⟩, ⟨.polynomial 58, [5, 95, 37], ⟨45, true, (354317/1000000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (354317/1000000)⟩, ⟨34, true, (183283/500000)⟩, ⟨28, true, (10443/31250)⟩, ⟨269, true, (264803/1000000)⟩, ⟨689, true, (146759/1000000)⟩, ⟨178, true, (106471/1000000)⟩, ⟨47, true, (23481/200000)⟩, ⟨26, true, (9261/62500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [6, 91, 13], ⟨49, true, (5029/15625)⟩⟩, ⟨.polynomial 75, [24, 88, 83], ⟨234, true, (70271/250000)⟩⟩, ⟨.polynomial 21, [10, 86, 18], ⟨258, true, (378767/1000000)⟩⟩, ⟨.polynomial 22, [87, 6, 7], ⟨289, true, (252281/500000)⟩⟩, ⟨.polynomial 61, [82, 81, 8], ⟨389, true, (332759/1000000)⟩⟩, ⟨.polynomial 62, [78, 18, 47], ⟨149, true, (164401/500000)⟩⟩, ⟨.polynomial 25, [76, 43, 11], ⟨158, true, (168349/500000)⟩⟩, ⟨.polynomial 70, [37, 61], ⟨357, true, (29747/200000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (29747/200000)⟩, ⟨158, true, (168349/500000)⟩, ⟨149, true, (164401/500000)⟩, ⟨389, true, (332759/1000000)⟩, ⟨289, true, (252281/500000)⟩, ⟨258, true, (378767/1000000)⟩, ⟨234, true, (70271/250000)⟩, ⟨49, true, (5029/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [6], ⟨123, true, (70271/250000)⟩⟩, ⟨.polynomial 27, [36], ⟨134, false, (83761/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 94, 102, 17, 10, 31, 85], ⟨456, true, (156017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 95, 103, 18, 29, 99, 31], ⟨146, true, (94091/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [76, 96, 104, 19, 11, 34, 83], ⟨469, true, (43321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [77, 97, 105, 20, 45, 10], ⟨568, true, (6309/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [76, 92, 106, 24, 20, 44, 60], ⟨467, true, (156127/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 53, 111, 21, 108, 9, 84], ⟨179, true, (62391/500000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (62391/500000)⟩, ⟨467, true, (156127/1000000)⟩, ⟨568, true, (6309/50000)⟩, ⟨469, true, (43321/250000)⟩, ⟨146, true, (94091/500000)⟩, ⟨456, true, (156017/1000000)⟩, ⟨134, false, (83761/125000)⟩, ⟨123, true, (70271/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [76, 98, 103, 39, 31, 30, 89], ⟨167, true, (10901/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [7, 5, 26, 99, 70, 68], ⟨169, false, (22963/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 3, 97, 100, 37, 36, 112], ⟨16, true, (5077/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [60, 4, 98, 101, 17, 58], ⟨236, true, (95437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [61, 5, 99, 102, 11, 108, 35], ⟨126, true, (226507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 6, 100, 103, 11, 94], ⟨146, false, (213561/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [74, 92, 95, 60, 58, 57, 120], ⟨27, true, (30331/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 93, 96, 61, 70, 55, 40], ⟨78, true, (2767/15625)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (2767/15625)⟩, ⟨27, true, (30331/200000)⟩, ⟨146, false, (213561/500000)⟩, ⟨126, true, (226507/1000000)⟩, ⟨236, true, (95437/1000000)⟩, ⟨16, true, (5077/50000)⟩, ⟨169, false, (22963/40000)⟩, ⟨167, true, (10901/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨78, true, (2767/15625)⟩, ⟨27, true, (30331/200000)⟩, ⟨146, false, (213561/500000)⟩, ⟨126, true, (226507/1000000)⟩, ⟨236, true, (95437/1000000)⟩, ⟨16, true, (5077/50000)⟩, ⟨169, false, (22963/40000)⟩, ⟨167, true, (10901/100000)⟩, ⟨179, true, (62391/500000)⟩, ⟨467, true, (156127/1000000)⟩, ⟨568, true, (6309/50000)⟩, ⟨469, true, (43321/250000)⟩, ⟨456, true, (156017/1000000)⟩, ⟨134, false, (83761/125000)⟩, ⟨123, true, (70271/250000)⟩, ⟨357, true, (29747/200000)⟩, ⟨158, true, (168349/500000)⟩, ⟨389, true, (332759/1000000)⟩, ⟨289, true, (252281/500000)⟩, ⟨234, true, (70271/250000)⟩, ⟨34, true, (183283/500000)⟩, ⟨28, true, (10443/31250)⟩, ⟨689, true, (146759/1000000)⟩, ⟨178, true, (106471/1000000)⟩, ⟨47, true, (23481/200000)⟩, ⟨26, true, (9261/62500)⟩, ⟨256, true, (161129/1000000)⟩, ⟨46, true, (161013/1000000)⟩, ⟨789, true, (53983/500000)⟩, ⟨479, true, (111451/1000000)⟩, ⟨137, true, (40759/250000)⟩, ⟨13, true, (26521/250000)⟩, ⟨239, true, (304731/1000000)⟩, ⟨145, true, (41239/125000)⟩, ⟨69, true, (336879/1000000)⟩, ⟨39, true, (78413/200000)⟩, ⟨457, true, (17989/125000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 43, 48, 51, 55, 57, 62, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 60, 63, 36, 44, 13], ⟨347, false, (546549/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 9, 30, 64, 21, 32, 36], ⟨37, true, (104381/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 10, 31, 65, 29, 7, 36], ⟨67, true, (76229/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [44, 11, 32, 66, 22, 17, 35], ⟨237, true, (35613/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 12, 33, 67, 66, 60, 26], ⟨678, true, (50843/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 60, 13, 12, 38, 17, 69], ⟨457, true, (145077/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [12, 61, 14, 13, 22, 16, 63], ⟨578, true, (139691/1000000)⟩⟩, ⟨.polynomial 64, [28, 55], ⟨24, true, (53733/250000)⟩⟩]
def state34 : List Endpoint := [⟨24, true, (53733/250000)⟩, ⟨578, true, (139691/1000000)⟩, ⟨457, true, (145077/1000000)⟩, ⟨678, true, (50843/500000)⟩, ⟨237, true, (35613/125000)⟩, ⟨67, true, (76229/500000)⟩, ⟨37, true, (104381/500000)⟩, ⟨347, false, (546549/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [9, 93, 83], ⟨25, true, (67531/200000)⟩⟩, ⟨.polynomial 65, [7, 94, 24], ⟨35, true, (450497/1000000)⟩⟩, ⟨.polynomial 31, [8, 90, 76], ⟨39, true, (197381/500000)⟩⟩, ⟨.polynomial 32, [35, 96, 5], ⟨45, true, (177741/500000)⟩⟩, ⟨.polynomial 33, [97, 12, 5], ⟨58, true, (409779/1000000)⟩⟩, ⟨.polynomial 34, [10, 93, 68], ⟨69, true, (169229/500000)⟩⟩, ⟨.polynomial 76, [18, 91, 86], ⟨234, true, (281437/1000000)⟩⟩, ⟨.polynomial 71, [41, 89, 25], ⟨258, true, (380309/1000000)⟩⟩]
def state35 : List Endpoint := [⟨258, true, (380309/1000000)⟩, ⟨234, true, (281437/1000000)⟩, ⟨69, true, (169229/500000)⟩, ⟨58, true, (409779/1000000)⟩, ⟨45, true, (177741/500000)⟩, ⟨39, true, (197381/500000)⟩, ⟨35, true, (450497/1000000)⟩, ⟨25, true, (67531/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [19, 90, 72], ⟨128, true, (412507/1000000)⟩⟩, ⟨.polynomial 36, [89, 86, 26], ⟨347, true, (342127/1000000)⟩⟩, ⟨.polynomial 37, [90, 85, 29], ⟨349, true, (89821/250000)⟩⟩, ⟨.polynomial 38, [49, 85, 27], ⟨139, true, (190409/500000)⟩⟩, ⟨.polynomial 39, [89, 88, 15], ⟨378, true, (143843/500000)⟩⟩, ⟨.polynomial 41, [15, 84, 81], ⟨145, true, (331077/1000000)⟩⟩, ⟨.polynomial 42, [85, 51, 30], ⟨149, true, (329233/1000000)⟩⟩, ⟨.polynomial 43, [30, 31, 78], ⟨169, true, (40849/125000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (40849/125000)⟩, ⟨149, true, (329233/1000000)⟩, ⟨145, true, (331077/1000000)⟩, ⟨378, true, (143843/500000)⟩, ⟨139, true, (190409/500000)⟩, ⟨349, true, (89821/250000)⟩, ⟨347, true, (342127/1000000)⟩, ⟨128, true, (412507/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [47, 32, 52], ⟨189, true, (339219/1000000)⟩⟩, ⟨.polynomial 45, [10, 5, 39, 6, 38], ⟨239, true, (310653/1000000)⟩⟩, ⟨.polynomial 72, [11, 95, 22, 98, 25], ⟨236, true, (96367/1000000)⟩⟩, ⟨.polynomial 3, [12, 90, 105, 9, 40], ⟨247, true, (51151/200000)⟩⟩, ⟨.polynomial 47, [13, 5, 106, 9, 41], ⟨249, true, (4573/12500)⟩⟩, ⟨.polynomial 73, [107, 41, 106, 7, 31], ⟨245, true, (56779/250000)⟩⟩, ⟨.polynomial 4, [108, 95, 106, 8, 79], ⟨148, true, (95537/500000)⟩⟩, ⟨.polynomial 48, [118, 11, 113, 45, 77], ⟨13, true, (106947/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (106947/1000000)⟩, ⟨148, true, (95537/500000)⟩, ⟨245, true, (56779/250000)⟩, ⟨249, true, (4573/12500)⟩, ⟨247, true, (51151/200000)⟩, ⟨236, true, (96367/1000000)⟩, ⟨239, true, (310653/1000000)⟩, ⟨189, true, (339219/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 5, [119, 9, 114, 110, 78], ⟨14, true, (121771/1000000)⟩⟩, ⟨.polynomial 49, [120, 8, 115, 16, 79], ⟨18, true, (6073/50000)⟩⟩, ⟨.polynomial 74, [21, 108, 115, 18, 88], ⟨568, true, (63829/500000)⟩⟩, ⟨.polynomial 6, [113, 120, 98, 26, 7, 121, 86], ⟨127, true, (27437/200000)⟩⟩, ⟨.polynomial 7, [109, 121, 99, 26, 18, 122, 87], ⟨137, true, (41009/250000)⟩⟩, ⟨.polynomial 51, [19, 121, 103, 25, 18, 122, 90], ⟨479, true, (112141/1000000)⟩⟩, ⟨.polynomial 52, [17, 122, 55, 123, 104, 25, 91], ⟨789, true, (109311/1000000)⟩⟩, ⟨.polynomial 8, [115, 25, 100, 64, 10, 120, 84], ⟨46, true, (6491/40000)⟩⟩]
def state38 : List Endpoint := [⟨46, true, (6491/40000)⟩, ⟨789, true, (109311/1000000)⟩, ⟨479, true, (112141/1000000)⟩, ⟨137, true, (41009/250000)⟩, ⟨127, true, (27437/200000)⟩, ⟨568, true, (63829/500000)⟩, ⟨18, true, (6073/50000)⟩, ⟨14, true, (121771/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨46, true, (6491/40000)⟩, ⟨789, true, (109311/1000000)⟩, ⟨479, true, (112141/1000000)⟩, ⟨137, true, (41009/250000)⟩, ⟨127, true, (27437/200000)⟩, ⟨568, true, (63829/500000)⟩, ⟨18, true, (6073/50000)⟩, ⟨14, true, (121771/1000000)⟩, ⟨13, true, (106947/1000000)⟩, ⟨148, true, (95537/500000)⟩, ⟨245, true, (56779/250000)⟩, ⟨249, true, (4573/12500)⟩, ⟨236, true, (96367/1000000)⟩, ⟨239, true, (310653/1000000)⟩, ⟨169, true, (40849/125000)⟩, ⟨149, true, (329233/1000000)⟩, ⟨145, true, (331077/1000000)⟩, ⟨139, true, (190409/500000)⟩, ⟨349, true, (89821/250000)⟩, ⟨347, true, (342127/1000000)⟩, ⟨128, true, (412507/1000000)⟩, ⟨234, true, (281437/1000000)⟩, ⟨69, true, (169229/500000)⟩, ⟨58, true, (409779/1000000)⟩, ⟨39, true, (197381/500000)⟩, ⟨25, true, (67531/200000)⟩, ⟨24, true, (53733/250000)⟩, ⟨578, true, (139691/1000000)⟩, ⟨457, true, (145077/1000000)⟩, ⟨237, true, (35613/125000)⟩, ⟨37, true, (104381/500000)⟩, ⟨347, false, (546549/1000000)⟩, ⟨179, true, (62391/500000)⟩, ⟨469, true, (43321/250000)⟩, ⟨456, true, (156017/1000000)⟩, ⟨134, false, (83761/125000)⟩, ⟨123, true, (70271/250000)⟩, ⟨289, true, (252281/500000)⟩, ⟨28, true, (10443/31250)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 34, 36, 38, 39, 48, 51, 52, 53, 54, 58, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [69, 38, 22, 81, 24, 76, 47], ⟨36, true, (22651/200000)⟩⟩, ⟨.polynomial 54, [15, 82, 70, 21, 18, 77, 48], ⟨136, true, (118849/1000000)⟩⟩, ⟨.polynomial 66, [12, 0, 36, 38, 81, 74, 37], ⟨256, true, (164631/1000000)⟩⟩, ⟨.polynomial 67, [79, 33, 86, 32, 41, 74, 44], ⟨26, true, (37409/250000)⟩⟩, ⟨.polynomial 55, [11, 72, 69, 28, 89, 22, 49], ⟨47, true, (29511/250000)⟩⟩, ⟨.polynomial 68, [83, 37, 68, 9, 42, 70, 54], ⟨178, true, (26953/250000)⟩⟩, ⟨.polynomial 57, [21, 76, 23, 70, 24, 64, 41], ⟨689, true, (14841/100000)⟩⟩, ⟨.polynomial 17, [28, 21, 87, 76, 43, 40, 42], ⟨269, true, (67211/250000)⟩⟩]
def state39 : List Endpoint := [⟨269, true, (67211/250000)⟩, ⟨689, true, (14841/100000)⟩, ⟨178, true, (26953/250000)⟩, ⟨47, true, (29511/250000)⟩, ⟨26, true, (37409/250000)⟩, ⟨256, true, (164631/1000000)⟩, ⟨136, true, (118849/1000000)⟩, ⟨36, true, (22651/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 69, [4, 91, 84], ⟨28, true, (83909/250000)⟩⟩, ⟨.polynomial 19, [8, 9, 83], ⟨34, true, (36853/100000)⟩⟩, ⟨.polynomial 58, [5, 97, 38], ⟨45, true, (356121/1000000)⟩⟩, ⟨.polynomial 59, [6, 93, 13], ⟨49, true, (64637/200000)⟩⟩, ⟨.polynomial 75, [24, 91, 86], ⟨234, true, (282367/1000000)⟩⟩, ⟨.polynomial 21, [10, 89, 18], ⟨258, true, (385289/1000000)⟩⟩, ⟨.polynomial 22, [90, 6, 7], ⟨289, true, (255127/500000)⟩⟩, ⟨.polynomial 61, [85, 84, 8], ⟨389, true, (33441/100000)⟩⟩]
def state40 : List Endpoint := [⟨389, true, (33441/100000)⟩, ⟨289, true, (255127/500000)⟩, ⟨258, true, (385289/1000000)⟩, ⟨234, true, (282367/1000000)⟩, ⟨49, true, (64637/200000)⟩, ⟨45, true, (356121/1000000)⟩, ⟨34, true, (36853/100000)⟩, ⟨28, true, (83909/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [81, 18, 48], ⟨149, true, (329923/1000000)⟩⟩, ⟨.polynomial 25, [79, 44, 11], ⟨158, true, (340503/1000000)⟩⟩, ⟨.polynomial 70, [37, 64], ⟨357, true, (2338/15625)⟩⟩, ⟨.polynomial 26, [6], ⟨123, true, (282367/1000000)⟩⟩, ⟨.polynomial 27, [36], ⟨134, false, (668923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 97, 104, 17, 10, 31, 88], ⟨456, true, (157183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 98, 105, 18, 29, 102, 31], ⟨146, true, (11793/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [79, 99, 106, 19, 11, 34, 86], ⟨469, true, (43569/250000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (43569/250000)⟩, ⟨146, true, (11793/62500)⟩, ⟨456, true, (157183/1000000)⟩, ⟨134, false, (668923/1000000)⟩, ⟨123, true, (282367/1000000)⟩, ⟨357, true, (2338/15625)⟩, ⟨158, true, (340503/1000000)⟩, ⟨149, true, (329923/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [80, 100, 107, 20, 47, 10], ⟨568, true, (128463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [79, 95, 108, 24, 20, 44, 64], ⟨467, true, (31377/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 54, 113, 21, 110, 9, 87], ⟨179, true, (124933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [79, 101, 106, 39, 31, 30, 92], ⟨167, true, (21847/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [7, 5, 26, 102, 73, 71], ⟨169, false, (573741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [60, 3, 100, 103, 37, 36, 114], ⟨16, true, (101899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [61, 4, 101, 104, 17, 59], ⟨236, true, (48263/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [62, 5, 102, 105, 11, 111, 35], ⟨126, true, (113867/500000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (113867/500000)⟩, ⟨236, true, (48263/500000)⟩, ⟨16, true, (101899/1000000)⟩, ⟨169, false, (573741/1000000)⟩, ⟨167, true, (21847/200000)⟩, ⟨179, true, (124933/1000000)⟩, ⟨467, true, (31377/200000)⟩, ⟨568, true, (128463/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨126, true, (113867/500000)⟩, ⟨236, true, (48263/500000)⟩, ⟨16, true, (101899/1000000)⟩, ⟨169, false, (573741/1000000)⟩, ⟨167, true, (21847/200000)⟩, ⟨179, true, (124933/1000000)⟩, ⟨467, true, (31377/200000)⟩, ⟨568, true, (128463/1000000)⟩, ⟨469, true, (43569/250000)⟩, ⟨456, true, (157183/1000000)⟩, ⟨134, false, (668923/1000000)⟩, ⟨123, true, (282367/1000000)⟩, ⟨357, true, (2338/15625)⟩, ⟨158, true, (340503/1000000)⟩, ⟨389, true, (33441/100000)⟩, ⟨289, true, (255127/500000)⟩, ⟨234, true, (282367/1000000)⟩, ⟨34, true, (36853/100000)⟩, ⟨28, true, (83909/250000)⟩, ⟨689, true, (14841/100000)⟩, ⟨178, true, (26953/250000)⟩, ⟨47, true, (29511/250000)⟩, ⟨26, true, (37409/250000)⟩, ⟨256, true, (164631/1000000)⟩, ⟨46, true, (6491/40000)⟩, ⟨789, true, (109311/1000000)⟩, ⟨479, true, (112141/1000000)⟩, ⟨137, true, (41009/250000)⟩, ⟨18, true, (6073/50000)⟩, ⟨13, true, (106947/1000000)⟩, ⟨239, true, (310653/1000000)⟩, ⟨145, true, (331077/1000000)⟩, ⟨69, true, (169229/500000)⟩, ⟨58, true, (409779/1000000)⟩, ⟨39, true, (197381/500000)⟩, ⟨25, true, (67531/200000)⟩, ⟨24, true, (53733/250000)⟩, ⟨457, true, (145077/1000000)⟩, ⟨347, false, (546549/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 22, 23, 25, 26, 27, 28, 29, 32, 33, 34, 35, 38, 40, 45, 48, 54, 55, 56, 57, 58, 60, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [38, 6, 71, 74, 10, 65], ⟨146, false, (425453/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [45, 63, 66, 38, 37, 36, 90], ⟨27, true, (152231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 64, 67, 39, 42, 35, 30], ⟨78, true, (179471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 65, 68, 40, 49, 13], ⟨347, false, (3411/6250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [47, 9, 30, 69, 21, 33, 38], ⟨37, true, (52557/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 10, 31, 70, 29, 7, 37], ⟨67, true, (76613/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [49, 11, 32, 71, 22, 17, 36], ⟨237, true, (286937/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 12, 33, 72, 71, 65, 26], ⟨678, true, (1593/15625)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (1593/15625)⟩, ⟨237, true, (286937/1000000)⟩, ⟨67, true, (76613/500000)⟩, ⟨37, true, (52557/250000)⟩, ⟨347, false, (3411/6250)⟩, ⟨78, true, (179471/1000000)⟩, ⟨27, true, (152231/1000000)⟩, ⟨146, false, (425453/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 65, 13, 12, 39, 17, 74], ⟨457, true, (72783/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [12, 66, 14, 13, 22, 16, 68], ⟨578, true, (3521/25000)⟩⟩, ⟨.polynomial 64, [28, 60], ⟨24, true, (215871/1000000)⟩⟩, ⟨.polynomial 29, [9, 98, 88], ⟨25, true, (338231/1000000)⟩⟩, ⟨.polynomial 65, [7, 99, 24], ⟨35, true, (22643/50000)⟩⟩, ⟨.polynomial 31, [8, 95, 81], ⟨39, true, (99057/250000)⟩⟩, ⟨.polynomial 32, [35, 101, 5], ⟨45, true, (35661/100000)⟩⟩, ⟨.polynomial 33, [102, 12, 5], ⟨58, true, (413311/1000000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (413311/1000000)⟩, ⟨45, true, (35661/100000)⟩, ⟨39, true, (99057/250000)⟩, ⟨35, true, (22643/50000)⟩, ⟨25, true, (338231/1000000)⟩, ⟨24, true, (215871/1000000)⟩, ⟨578, true, (3521/25000)⟩, ⟨457, true, (72783/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [10, 98, 73], ⟨69, true, (169613/500000)⟩⟩, ⟨.polynomial 76, [18, 96, 91], ⟨234, true, (141263/500000)⟩⟩, ⟨.polynomial 71, [41, 94, 25], ⟨258, true, (193047/500000)⟩⟩, ⟨.polynomial 35, [19, 95, 77], ⟨128, true, (206867/500000)⟩⟩, ⟨.polynomial 36, [94, 91, 26], ⟨347, true, (68577/200000)⟩⟩, ⟨.polynomial 37, [95, 90, 29], ⟨349, true, (90069/250000)⟩⟩, ⟨.polynomial 38, [49, 90, 27], ⟨139, true, (381969/1000000)⟩⟩, ⟨.polynomial 39, [94, 93, 15], ⟨378, true, (17997/62500)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (17997/62500)⟩, ⟨139, true, (381969/1000000)⟩, ⟨349, true, (90069/250000)⟩, ⟨347, true, (68577/200000)⟩, ⟨128, true, (206867/500000)⟩, ⟨258, true, (193047/500000)⟩, ⟨234, true, (141263/500000)⟩, ⟨69, true, (169613/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 41, [15, 89, 86], ⟨145, true, (165783/500000)⟩⟩, ⟨.polynomial 42, [90, 51, 30], ⟨149, true, (165037/500000)⟩⟩, ⟨.polynomial 43, [30, 31, 83], ⟨169, true, (5112/15625)⟩⟩, ⟨.polynomial 44, [47, 32, 52], ⟨189, true, (42757/125000)⟩⟩, ⟨.polynomial 45, [10, 5, 39, 6, 38], ⟨239, true, (4897/15625)⟩⟩, ⟨.polynomial 72, [11, 100, 22, 103, 25], ⟨236, true, (97039/1000000)⟩⟩, ⟨.polynomial 3, [12, 95, 110, 9, 40], ⟨247, true, (256833/1000000)⟩⟩, ⟨.polynomial 47, [13, 5, 111, 9, 41], ⟨249, true, (367997/1000000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (367997/1000000)⟩, ⟨247, true, (256833/1000000)⟩, ⟨236, true, (97039/1000000)⟩, ⟨239, true, (4897/15625)⟩, ⟨189, true, (42757/125000)⟩, ⟨169, true, (5112/15625)⟩, ⟨149, true, (165037/500000)⟩, ⟨145, true, (165783/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨249, true, (367997/1000000)⟩, ⟨247, true, (256833/1000000)⟩, ⟨236, true, (97039/1000000)⟩, ⟨239, true, (4897/15625)⟩, ⟨189, true, (42757/125000)⟩, ⟨169, true, (5112/15625)⟩, ⟨149, true, (165037/500000)⟩, ⟨145, true, (165783/500000)⟩, ⟨378, true, (17997/62500)⟩, ⟨139, true, (381969/1000000)⟩, ⟨349, true, (90069/250000)⟩, ⟨347, true, (68577/200000)⟩, ⟨128, true, (206867/500000)⟩, ⟨258, true, (193047/500000)⟩, ⟨234, true, (141263/500000)⟩, ⟨69, true, (169613/500000)⟩, ⟨58, true, (413311/1000000)⟩, ⟨45, true, (35661/100000)⟩, ⟨39, true, (99057/250000)⟩, ⟨35, true, (22643/50000)⟩, ⟨25, true, (338231/1000000)⟩, ⟨24, true, (215871/1000000)⟩, ⟨578, true, (3521/25000)⟩, ⟨457, true, (72783/500000)⟩, ⟨237, true, (286937/1000000)⟩, ⟨37, true, (52557/250000)⟩, ⟨347, false, (3411/6250)⟩, ⟨146, false, (425453/1000000)⟩, ⟨179, true, (124933/1000000)⟩, ⟨469, true, (43569/250000)⟩, ⟨456, true, (157183/1000000)⟩, ⟨134, false, (668923/1000000)⟩, ⟨123, true, (282367/1000000)⟩, ⟨389, true, (33441/100000)⟩, ⟨289, true, (255127/500000)⟩, ⟨28, true, (83909/250000)⟩, ⟨26, true, (37409/250000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 31, 37, 40, 41, 42, 43, 46, 47, 50, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 73, [78, 30, 77, 7, 27], ⟨245, true, (229277/1000000)⟩⟩, ⟨.polynomial 4, [79, 66, 77, 8, 50], ⟨148, true, (23909/125000)⟩⟩, ⟨.polynomial 48, [89, 11, 84, 34, 48], ⟨13, true, (5367/50000)⟩⟩, ⟨.polynomial 5, [90, 9, 85, 81, 49], ⟨14, true, (121907/1000000)⟩⟩, ⟨.polynomial 49, [91, 8, 86, 16, 50], ⟨18, true, (122117/1000000)⟩⟩, ⟨.polynomial 74, [21, 79, 86, 18, 59], ⟨568, true, (32291/250000)⟩⟩, ⟨.polynomial 6, [84, 91, 69, 26, 7, 92, 57], ⟨127, true, (2147/15625)⟩⟩, ⟨.polynomial 7, [80, 92, 70, 26, 18, 93, 58], ⟨137, true, (20557/125000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (20557/125000)⟩, ⟨127, true, (2147/15625)⟩, ⟨568, true, (32291/250000)⟩, ⟨18, true, (122117/1000000)⟩, ⟨14, true, (121907/1000000)⟩, ⟨13, true, (5367/50000)⟩, ⟨148, true, (23909/125000)⟩, ⟨245, true, (229277/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 51, [19, 92, 74, 25, 18, 93, 61], ⟨479, true, (56223/500000)⟩⟩, ⟨.polynomial 52, [17, 93, 42, 94, 75, 25, 62], ⟨789, true, (109889/1000000)⟩⟩, ⟨.polynomial 8, [86, 25, 71, 46, 10, 91, 55], ⟨46, true, (162903/1000000)⟩⟩, ⟨.polynomial 53, [78, 46, 26, 90, 29, 85, 56], ⟨36, true, (113647/1000000)⟩⟩, ⟨.polynomial 54, [17, 91, 79, 24, 21, 86, 57], ⟨136, true, (119141/1000000)⟩⟩, ⟨.polynomial 66, [12, 0, 43, 45, 90, 83, 44], ⟨256, true, (166193/1000000)⟩⟩, ⟨.polynomial 67, [88, 39, 95, 38, 49, 83, 53], ⟨26, true, (37633/250000)⟩⟩, ⟨.polynomial 55, [11, 81, 78, 33, 98, 25, 58], ⟨47, true, (59197/500000)⟩⟩]
def state48 : List Endpoint := [⟨47, true, (59197/500000)⟩, ⟨26, true, (37633/250000)⟩, ⟨256, true, (166193/1000000)⟩, ⟨136, true, (119141/1000000)⟩, ⟨36, true, (113647/1000000)⟩, ⟨46, true, (162903/1000000)⟩, ⟨789, true, (109889/1000000)⟩, ⟨479, true, (56223/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [92, 44, 77, 9, 50, 79, 63], ⟨178, true, (108487/1000000)⟩⟩, ⟨.polynomial 57, [23, 85, 26, 79, 27, 73, 48], ⟨689, true, (149083/1000000)⟩⟩, ⟨.polynomial 17, [32, 23, 96, 85, 50, 47, 49], ⟨269, true, (135377/500000)⟩⟩, ⟨.polynomial 69, [4, 100, 93], ⟨28, true, (84133/250000)⟩⟩, ⟨.polynomial 19, [8, 9, 92], ⟨34, true, (7391/20000)⟩⟩, ⟨.polynomial 58, [5, 106, 44], ⟨45, true, (2231/6250)⟩⟩, ⟨.polynomial 59, [6, 102, 13], ⟨49, true, (1012/3125)⟩⟩, ⟨.polynomial 75, [25, 100, 95], ⟨234, true, (283039/1000000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (283039/1000000)⟩, ⟨49, true, (1012/3125)⟩, ⟨45, true, (2231/6250)⟩, ⟨34, true, (7391/20000)⟩, ⟨28, true, (84133/250000)⟩, ⟨269, true, (135377/500000)⟩, ⟨689, true, (149083/1000000)⟩, ⟨178, true, (108487/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 21, [10, 98, 18], ⟨258, true, (388357/1000000)⟩⟩, ⟨.polynomial 22, [99, 6, 7], ⟨289, true, (512837/1000000)⟩⟩, ⟨.polynomial 61, [94, 93, 8], ⟨389, true, (335083/1000000)⟩⟩, ⟨.polynomial 62, [90, 18, 55], ⟨149, true, (330379/1000000)⟩⟩, ⟨.polynomial 25, [88, 50, 11], ⟨158, true, (342327/1000000)⟩⟩, ⟨.polynomial 70, [40, 73], ⟨357, true, (149963/1000000)⟩⟩, ⟨.polynomial 26, [6], ⟨123, true, (283039/1000000)⟩⟩, ⟨.polynomial 27, [38], ⟨134, false, (334217/500000)⟩⟩]
def state50 : List Endpoint := [⟨134, false, (334217/500000)⟩, ⟨123, true, (283039/1000000)⟩, ⟨357, true, (149963/1000000)⟩, ⟨158, true, (342327/1000000)⟩, ⟨149, true, (330379/1000000)⟩, ⟨389, true, (335083/1000000)⟩, ⟨289, true, (512837/1000000)⟩, ⟨258, true, (388357/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 106, 113, 17, 10, 31, 97], ⟨456, true, (39417/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 107, 114, 18, 29, 111, 31], ⟨146, true, (94463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [88, 108, 115, 19, 11, 34, 95], ⟨469, true, (17473/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [89, 109, 116, 20, 51, 10], ⟨568, true, (12953/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 104, 117, 24, 20, 47, 73], ⟨467, true, (157241/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [88, 60, 122, 21, 119, 9, 96], ⟨179, true, (62497/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [88, 110, 115, 40, 31, 30, 101], ⟨167, true, (54663/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [7, 5, 26, 111, 82, 80], ⟨169, false, (286803/500000)⟩⟩]
def state51 : List Endpoint := [⟨169, false, (286803/500000)⟩, ⟨167, true, (54663/500000)⟩, ⟨179, true, (62497/500000)⟩, ⟨467, true, (157241/1000000)⟩, ⟨568, true, (12953/100000)⟩, ⟨469, true, (17473/100000)⟩, ⟨146, true, (94463/500000)⟩, ⟨456, true, (39417/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨169, false, (286803/500000)⟩, ⟨167, true, (54663/500000)⟩, ⟨179, true, (62497/500000)⟩, ⟨467, true, (157241/1000000)⟩, ⟨568, true, (12953/100000)⟩, ⟨469, true, (17473/100000)⟩, ⟨456, true, (39417/250000)⟩, ⟨134, false, (334217/500000)⟩, ⟨123, true, (283039/1000000)⟩, ⟨357, true, (149963/1000000)⟩, ⟨158, true, (342327/1000000)⟩, ⟨389, true, (335083/1000000)⟩, ⟨289, true, (512837/1000000)⟩, ⟨234, true, (283039/1000000)⟩, ⟨34, true, (7391/20000)⟩, ⟨28, true, (84133/250000)⟩, ⟨689, true, (149083/1000000)⟩, ⟨178, true, (108487/1000000)⟩, ⟨47, true, (59197/500000)⟩, ⟨26, true, (37633/250000)⟩, ⟨256, true, (166193/1000000)⟩, ⟨46, true, (162903/1000000)⟩, ⟨789, true, (109889/1000000)⟩, ⟨479, true, (56223/500000)⟩, ⟨137, true, (20557/125000)⟩, ⟨127, true, (2147/15625)⟩, ⟨18, true, (122117/1000000)⟩, ⟨14, true, (121907/1000000)⟩, ⟨13, true, (5367/50000)⟩, ⟨239, true, (4897/15625)⟩, ⟨145, true, (165783/500000)⟩, ⟨69, true, (169613/500000)⟩, ⟨58, true, (413311/1000000)⟩, ⟨39, true, (99057/250000)⟩, ⟨25, true, (338231/1000000)⟩, ⟨24, true, (215871/1000000)⟩, ⟨457, true, (72783/500000)⟩, ⟨237, true, (286937/1000000)⟩, ⟨347, false, (3411/6250)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 35, 36, 37, 43, 47, 55, 56, 58, 60, 61, 63, 64, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 3, 71, 74, 28, 27, 85], ⟨16, true, (102057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [39, 4, 72, 75, 14, 38], ⟨236, true, (48563/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 5, 73, 76, 10, 82, 27], ⟨126, true, (114137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [41, 6, 74, 77, 10, 68], ⟨146, false, (212389/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [48, 66, 69, 40, 39, 38, 93], ⟨27, true, (38119/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 67, 70, 41, 45, 37, 31], ⟨78, true, (90243/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 68, 71, 42, 52, 13], ⟨347, false, (545429/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 9, 30, 72, 21, 35, 40], ⟨37, true, (210959/1000000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (210959/1000000)⟩, ⟨347, false, (545429/1000000)⟩, ⟨78, true, (90243/500000)⟩, ⟨27, true, (38119/250000)⟩, ⟨146, false, (212389/500000)⟩, ⟨126, true, (114137/500000)⟩, ⟨236, true, (48563/500000)⟩, ⟨16, true, (102057/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 10, 31, 73, 29, 7, 39], ⟨67, true, (153591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [52, 11, 32, 74, 22, 17, 38], ⟨237, true, (57589/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 12, 33, 75, 74, 68, 26], ⟨678, true, (102061/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 68, 13, 12, 41, 17, 77], ⟨457, true, (14577/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [12, 69, 14, 13, 22, 16, 71], ⟨578, true, (17673/125000)⟩⟩, ⟨.polynomial 64, [28, 63], ⟨24, true, (216447/1000000)⟩⟩, ⟨.polynomial 29, [9, 101, 91], ⟨25, true, (84619/250000)⟩⟩, ⟨.polynomial 65, [7, 102, 24], ⟨35, true, (226961/500000)⟩⟩]
def state53 : List Endpoint := [⟨35, true, (226961/500000)⟩, ⟨25, true, (84619/250000)⟩, ⟨24, true, (216447/1000000)⟩, ⟨578, true, (17673/125000)⟩, ⟨457, true, (14577/100000)⟩, ⟨678, true, (102061/1000000)⟩, ⟨237, true, (57589/200000)⟩, ⟨67, true, (153591/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [8, 98, 84], ⟨39, true, (396959/1000000)⟩⟩, ⟨.polynomial 32, [35, 104, 5], ⟨45, true, (89291/250000)⟩⟩, ⟨.polynomial 33, [105, 12, 5], ⟨58, true, (41487/100000)⟩⟩, ⟨.polynomial 34, [10, 101, 76], ⟨69, true, (339591/1000000)⟩⟩, ⟨.polynomial 76, [18, 99, 94], ⟨234, true, (141563/500000)⟩⟩, ⟨.polynomial 71, [41, 97, 25], ⟨258, true, (388723/1000000)⟩⟩, ⟨.polynomial 35, [19, 98, 80], ⟨128, true, (207137/500000)⟩⟩, ⟨.polynomial 36, [97, 94, 26], ⟨347, true, (343241/1000000)⟩⟩]
def state54 : List Endpoint := [⟨347, true, (343241/1000000)⟩, ⟨128, true, (207137/500000)⟩, ⟨258, true, (388723/1000000)⟩, ⟨234, true, (141563/500000)⟩, ⟨69, true, (339591/1000000)⟩, ⟨58, true, (41487/100000)⟩, ⟨45, true, (89291/250000)⟩, ⟨39, true, (396959/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 37, [98, 93, 29], ⟨349, true, (36073/100000)⟩⟩, ⟨.polynomial 38, [49, 93, 27], ⟨139, true, (7649/20000)⟩⟩, ⟨.polynomial 39, [97, 96, 15], ⟨378, true, (288061/1000000)⟩⟩, ⟨.polynomial 41, [15, 92, 89], ⟨145, true, (33177/100000)⟩⟩, ⟨.polynomial 42, [93, 51, 30], ⟨149, true, (8261/25000)⟩⟩, ⟨.polynomial 43, [30, 31, 86], ⟨169, true, (8183/25000)⟩⟩, ⟨.polynomial 44, [47, 32, 52], ⟨189, true, (34337/100000)⟩⟩, ⟨.polynomial 45, [10, 5, 39, 6, 38], ⟨239, true, (157369/500000)⟩⟩]
def state55 : List Endpoint := [⟨239, true, (157369/500000)⟩, ⟨189, true, (34337/100000)⟩, ⟨169, true, (8183/25000)⟩, ⟨149, true, (8261/25000)⟩, ⟨145, true, (33177/100000)⟩, ⟨378, true, (288061/1000000)⟩, ⟨139, true, (7649/20000)⟩, ⟨349, true, (36073/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨239, true, (157369/500000)⟩, ⟨189, true, (34337/100000)⟩, ⟨169, true, (8183/25000)⟩, ⟨149, true, (8261/25000)⟩, ⟨145, true, (33177/100000)⟩, ⟨378, true, (288061/1000000)⟩, ⟨139, true, (7649/20000)⟩, ⟨349, true, (36073/100000)⟩, ⟨347, true, (343241/1000000)⟩, ⟨128, true, (207137/500000)⟩, ⟨258, true, (388723/1000000)⟩, ⟨234, true, (141563/500000)⟩, ⟨69, true, (339591/1000000)⟩, ⟨58, true, (41487/100000)⟩, ⟨45, true, (89291/250000)⟩, ⟨39, true, (396959/1000000)⟩, ⟨35, true, (226961/500000)⟩, ⟨25, true, (84619/250000)⟩, ⟨24, true, (216447/1000000)⟩, ⟨457, true, (14577/100000)⟩, ⟨237, true, (57589/200000)⟩, ⟨67, true, (153591/1000000)⟩, ⟨37, true, (210959/1000000)⟩, ⟨347, false, (545429/1000000)⟩, ⟨146, false, (212389/500000)⟩, ⟨179, true, (62497/500000)⟩, ⟨469, true, (17473/100000)⟩, ⟨456, true, (39417/250000)⟩, ⟨134, false, (334217/500000)⟩, ⟨123, true, (283039/1000000)⟩, ⟨389, true, (335083/1000000)⟩, ⟨289, true, (512837/1000000)⟩, ⟨28, true, (84133/250000)⟩, ⟨26, true, (37633/250000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 28, 34, 37, 38, 39, 40, 43, 44, 47, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [11, 66, 20, 69, 23], ⟨236, true, (24343/250000)⟩⟩, ⟨.polynomial 3, [12, 61, 76, 9, 29], ⟨247, true, (25733/100000)⟩⟩, ⟨.polynomial 47, [13, 5, 77, 9, 30], ⟨249, true, (184503/500000)⟩⟩, ⟨.polynomial 73, [78, 30, 77, 7, 27], ⟨245, true, (230171/1000000)⟩⟩, ⟨.polynomial 4, [79, 66, 77, 8, 50], ⟨148, true, (95677/500000)⟩⟩, ⟨.polynomial 48, [89, 11, 84, 34, 48], ⟨13, true, (53763/500000)⟩⟩, ⟨.polynomial 5, [90, 9, 85, 81, 49], ⟨14, true, (60983/500000)⟩⟩, ⟨.polynomial 49, [91, 8, 86, 16, 50], ⟨18, true, (7651/62500)⟩⟩]
def state56 : List Endpoint := [⟨18, true, (7651/62500)⟩, ⟨14, true, (60983/500000)⟩, ⟨13, true, (53763/500000)⟩, ⟨148, true, (95677/500000)⟩, ⟨245, true, (230171/1000000)⟩, ⟨249, true, (184503/500000)⟩, ⟨247, true, (25733/100000)⟩, ⟨236, true, (24343/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 74, [21, 79, 86, 18, 59], ⟨568, true, (129841/1000000)⟩⟩, ⟨.polynomial 6, [84, 91, 69, 26, 7, 92, 57], ⟨127, true, (34377/250000)⟩⟩, ⟨.polynomial 7, [80, 92, 70, 26, 18, 93, 58], ⟨137, true, (164647/1000000)⟩⟩, ⟨.polynomial 51, [19, 92, 74, 25, 18, 93, 61], ⟨479, true, (112591/1000000)⟩⟩, ⟨.polynomial 52, [17, 93, 42, 94, 75, 25, 62], ⟨789, true, (55069/500000)⟩⟩, ⟨.polynomial 8, [86, 25, 71, 46, 10, 91, 55], ⟨46, true, (163221/1000000)⟩⟩, ⟨.polynomial 53, [78, 46, 26, 90, 29, 85, 56], ⟨36, true, (56929/500000)⟩⟩, ⟨.polynomial 54, [17, 91, 79, 24, 21, 86, 57], ⟨136, true, (59633/500000)⟩⟩]
def state57 : List Endpoint := [⟨136, true, (59633/500000)⟩, ⟨36, true, (56929/500000)⟩, ⟨46, true, (163221/1000000)⟩, ⟨789, true, (55069/500000)⟩, ⟨479, true, (112591/1000000)⟩, ⟨137, true, (164647/1000000)⟩, ⟨127, true, (34377/250000)⟩, ⟨568, true, (129841/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 66, [12, 0, 43, 45, 90, 83, 44], ⟨256, true, (1043/6250)⟩⟩, ⟨.polynomial 67, [88, 39, 95, 37, 49, 83, 53], ⟨26, true, (4719/31250)⟩⟩, ⟨.polynomial 55, [11, 81, 78, 33, 98, 25, 58], ⟨47, true, (59281/500000)⟩⟩, ⟨.polynomial 68, [92, 44, 77, 9, 50, 79, 63], ⟨178, true, (108791/1000000)⟩⟩, ⟨.polynomial 57, [23, 85, 26, 79, 27, 73, 48], ⟨689, true, (149373/1000000)⟩⟩, ⟨.polynomial 17, [32, 23, 96, 85, 50, 47, 49], ⟨269, true, (135839/500000)⟩⟩, ⟨.polynomial 69, [4, 100, 93], ⟨28, true, (21063/62500)⟩⟩, ⟨.polynomial 19, [8, 9, 92], ⟨34, true, (370079/1000000)⟩⟩]
def state58 : List Endpoint := [⟨34, true, (370079/1000000)⟩, ⟨28, true, (21063/62500)⟩, ⟨269, true, (135839/500000)⟩, ⟨689, true, (149373/1000000)⟩, ⟨178, true, (108791/1000000)⟩, ⟨47, true, (59281/500000)⟩, ⟨26, true, (4719/31250)⟩, ⟨256, true, (1043/6250)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 58, [5, 106, 43], ⟨45, true, (89333/250000)⟩⟩, ⟨.polynomial 59, [6, 102, 13], ⟨49, true, (324153/1000000)⟩⟩, ⟨.polynomial 75, [25, 100, 95], ⟨234, true, (70843/250000)⟩⟩, ⟨.polynomial 21, [10, 98, 18], ⟨258, true, (389721/1000000)⟩⟩, ⟨.polynomial 22, [99, 6, 7], ⟨289, true, (514051/1000000)⟩⟩, ⟨.polynomial 61, [94, 93, 8], ⟨389, true, (335373/1000000)⟩⟩, ⟨.polynomial 62, [90, 18, 55], ⟨149, true, (66117/200000)⟩⟩, ⟨.polynomial 70, [39, 72], ⟨357, true, (150119/1000000)⟩⟩]
def state59 : List Endpoint := [⟨357, true, (150119/1000000)⟩, ⟨149, true, (66117/200000)⟩, ⟨389, true, (335373/1000000)⟩, ⟨289, true, (514051/1000000)⟩, ⟨258, true, (389721/1000000)⟩, ⟨234, true, (70843/250000)⟩, ⟨49, true, (324153/1000000)⟩, ⟨45, true, (89333/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 26, [5], ⟨123, true, (70843/250000)⟩⟩, ⟨.polynomial 27, [37], ⟨134, false, (66823/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 105, 112, 16, 9, 30, 96], ⟨456, true, (157873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 106, 113, 17, 28, 110, 30], ⟨146, true, (189039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 107, 114, 18, 10, 33, 94], ⟨469, true, (5467/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [88, 108, 115, 19, 50, 9], ⟨568, true, (65001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 103, 116, 23, 19, 46, 72], ⟨467, true, (157411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 58, 121, 20, 118, 8, 95], ⟨179, true, (62511/500000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (62511/500000)⟩, ⟨467, true, (157411/1000000)⟩, ⟨568, true, (65001/500000)⟩, ⟨469, true, (5467/31250)⟩, ⟨146, true, (189039/1000000)⟩, ⟨456, true, (157873/1000000)⟩, ⟨134, false, (66823/100000)⟩, ⟨123, true, (70843/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨179, true, (62511/500000)⟩, ⟨467, true, (157411/1000000)⟩, ⟨568, true, (65001/500000)⟩, ⟨469, true, (5467/31250)⟩, ⟨146, true, (189039/1000000)⟩, ⟨456, true, (157873/1000000)⟩, ⟨134, false, (66823/100000)⟩, ⟨123, true, (70843/250000)⟩, ⟨357, true, (150119/1000000)⟩, ⟨389, true, (335373/1000000)⟩, ⟨289, true, (514051/1000000)⟩, ⟨234, true, (70843/250000)⟩, ⟨34, true, (370079/1000000)⟩, ⟨28, true, (21063/62500)⟩, ⟨689, true, (149373/1000000)⟩, ⟨178, true, (108791/1000000)⟩, ⟨47, true, (59281/500000)⟩, ⟨26, true, (4719/31250)⟩, ⟨136, true, (59633/500000)⟩, ⟨46, true, (163221/1000000)⟩, ⟨789, true, (55069/500000)⟩, ⟨479, true, (112591/1000000)⟩, ⟨137, true, (164647/1000000)⟩, ⟨127, true, (34377/250000)⟩, ⟨18, true, (7651/62500)⟩, ⟨14, true, (60983/500000)⟩, ⟨13, true, (53763/500000)⟩, ⟨236, true, (24343/250000)⟩, ⟨239, true, (157369/500000)⟩, ⟨145, true, (33177/100000)⟩, ⟨69, true, (339591/1000000)⟩, ⟨58, true, (41487/100000)⟩, ⟨39, true, (396959/1000000)⟩, ⟨25, true, (84619/250000)⟩, ⟨24, true, (216447/1000000)⟩, ⟨457, true, (14577/100000)⟩, ⟨237, true, (57589/200000)⟩, ⟨67, true, (153591/1000000)⟩, ⟨347, false, (545429/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨69, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 16, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 32, 33, 34, 39, 40, 44, 52, 53, 55, 57, 58, 59, 60, 61, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [42, 57, 81, 37, 31, 2, 59], ⟨578, true, (141633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [53, 74, 79, 28, 24, 23, 66], ⟨167, true, (109367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 6, 20, 75, 47, 45], ⟨169, false, (573549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 4, 74, 76, 29, 28, 87], ⟨16, true, (102131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [42, 5, 75, 77, 15, 40], ⟨236, true, (48707/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 6, 76, 78, 12, 84, 28], ⟨126, true, (57131/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [44, 7, 77, 79, 12, 71], ⟨146, false, (26531/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 69, 72, 42, 41, 40, 95], ⟨27, true, (4769/31250)⟩⟩]
def state61 : List Endpoint := [⟨27, true, (4769/31250)⟩, ⟨146, false, (26531/62500)⟩, ⟨126, true, (57131/250000)⟩, ⟨236, true, (48707/500000)⟩, ⟨16, true, (102131/1000000)⟩, ⟨169, false, (573549/1000000)⟩, ⟨167, true, (109367/1000000)⟩, ⟨578, true, (141633/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 70, 73, 43, 48, 39, 32], ⟨78, true, (180941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [53, 71, 74, 44, 55, 15], ⟨347, false, (545291/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [53, 10, 31, 75, 22, 36, 42], ⟨37, true, (5283/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [54, 11, 32, 76, 30, 7, 41], ⟨67, true, (19221/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [55, 12, 33, 77, 23, 19, 40], ⟨237, true, (288439/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [56, 13, 34, 78, 77, 71, 27], ⟨678, true, (25527/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 71, 14, 12, 43, 19, 80], ⟨457, true, (145857/1000000)⟩⟩, ⟨.polynomial 64, [28, 65], ⟨24, true, (108377/500000)⟩⟩]
def state62 : List Endpoint := [⟨24, true, (108377/500000)⟩, ⟨457, true, (145857/1000000)⟩, ⟨678, true, (25527/250000)⟩, ⟨237, true, (288439/1000000)⟩, ⟨67, true, (19221/125000)⟩, ⟨37, true, (5283/25000)⟩, ⟨347, false, (545291/1000000)⟩, ⟨78, true, (180941/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 29, [8, 102, 92], ⟨25, true, (21163/62500)⟩⟩, ⟨.polynomial 65, [6, 103, 25], ⟨35, true, (454439/1000000)⟩⟩, ⟨.polynomial 31, [7, 99, 86], ⟨39, true, (9933/25000)⟩⟩, ⟨.polynomial 32, [35, 105, 4], ⟨45, true, (357419/1000000)⟩⟩, ⟨.polynomial 33, [106, 11, 19], ⟨58, true, (207787/500000)⟩⟩, ⟨.polynomial 34, [9, 102, 78], ⟨69, true, (42471/125000)⟩⟩, ⟨.polynomial 76, [17, 100, 95], ⟨234, true, (141707/500000)⟩⟩, ⟨.polynomial 35, [17, 98, 81], ⟨128, true, (103631/250000)⟩⟩]
def state63 : List Endpoint := [⟨128, true, (103631/250000)⟩, ⟨234, true, (141707/500000)⟩, ⟨69, true, (42471/125000)⟩, ⟨58, true, (207787/500000)⟩, ⟨45, true, (357419/1000000)⟩, ⟨39, true, (9933/25000)⟩, ⟨35, true, (454439/1000000)⟩, ⟨25, true, (21163/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨128, true, (103631/250000)⟩, ⟨234, true, (141707/500000)⟩, ⟨69, true, (42471/125000)⟩, ⟨58, true, (207787/500000)⟩, ⟨45, true, (357419/1000000)⟩, ⟨39, true, (9933/25000)⟩, ⟨35, true, (454439/1000000)⟩, ⟨25, true, (21163/62500)⟩, ⟨24, true, (108377/500000)⟩, ⟨457, true, (145857/1000000)⟩, ⟨678, true, (25527/250000)⟩, ⟨237, true, (288439/1000000)⟩, ⟨37, true, (5283/25000)⟩, ⟨347, false, (545291/1000000)⟩, ⟨146, false, (26531/62500)⟩, ⟨167, true, (109367/1000000)⟩, ⟨179, true, (62511/500000)⟩, ⟨467, true, (157411/1000000)⟩, ⟨469, true, (5467/31250)⟩, ⟨456, true, (157873/1000000)⟩, ⟨134, false, (66823/100000)⟩, ⟨123, true, (70843/250000)⟩, ⟨389, true, (335373/1000000)⟩, ⟨289, true, (514051/1000000)⟩, ⟨28, true, (21063/62500)⟩, ⟨178, true, (108791/1000000)⟩, ⟨26, true, (4719/31250)⟩, ⟨789, true, (55069/500000)⟩, ⟨479, true, (112591/1000000)⟩, ⟨137, true, (164647/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 22, 24, 25, 27, 29, 30, 31, 33, 34, 37, 39, 41, 44, 45, 46, 63, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 36, [60, 58, 17], ⟨347, true, (343411/1000000)⟩⟩, ⟨.polynomial 37, [61, 57, 19], ⟨349, true, (22559/62500)⟩⟩, ⟨.polynomial 38, [31, 57, 18], ⟨139, true, (382669/1000000)⟩⟩, ⟨.polynomial 39, [61, 60, 13], ⟨378, true, (72027/250000)⟩⟩, ⟨.polynomial 41, [13, 56, 53], ⟨145, true, (331857/1000000)⟩⟩, ⟨.polynomial 42, [57, 33, 21], ⟨149, true, (330613/1000000)⟩⟩, ⟨.polynomial 43, [21, 22, 51], ⟨169, true, (327389/1000000)⟩⟩, ⟨.polynomial 44, [32, 23, 34], ⟨189, true, (343951/1000000)⟩⟩]
def state64 : List Endpoint := [⟨189, true, (343951/1000000)⟩, ⟨169, true, (327389/1000000)⟩, ⟨149, true, (330613/1000000)⟩, ⟨145, true, (331857/1000000)⟩, ⟨378, true, (72027/250000)⟩, ⟨139, true, (382669/1000000)⟩, ⟨349, true, (22559/62500)⟩, ⟨347, true, (343411/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [9, 5, 29, 6, 28], ⟨239, true, (315363/1000000)⟩⟩, ⟨.polynomial 72, [10, 67, 20, 69, 22], ⟨236, true, (9753/100000)⟩⟩, ⟨.polynomial 3, [11, 62, 76, 9, 30], ⟨247, true, (257557/1000000)⟩⟩, ⟨.polynomial 47, [12, 5, 77, 9, 31], ⟨249, true, (36947/100000)⟩⟩, ⟨.polynomial 73, [78, 31, 77, 7, 26], ⟨245, true, (57637/250000)⟩⟩, ⟨.polynomial 4, [79, 67, 77, 8, 52], ⟨148, true, (191389/1000000)⟩⟩, ⟨.polynomial 48, [89, 11, 84, 35, 51], ⟨13, true, (3363/31250)⟩⟩, ⟨.polynomial 5, [90, 9, 85, 81, 52], ⟨14, true, (60997/500000)⟩⟩]
def state65 : List Endpoint := [⟨14, true, (60997/500000)⟩, ⟨13, true, (3363/31250)⟩, ⟨148, true, (191389/1000000)⟩, ⟨245, true, (57637/250000)⟩, ⟨249, true, (36947/100000)⟩, ⟨247, true, (257557/1000000)⟩, ⟨236, true, (9753/100000)⟩, ⟨239, true, (315363/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [91, 8, 86, 16, 53], ⟨18, true, (122551/1000000)⟩⟩, ⟨.polynomial 6, [83, 90, 69, 24, 6, 91, 58], ⟨127, true, (34389/250000)⟩⟩, ⟨.polynomial 7, [79, 91, 70, 24, 17, 92, 59], ⟨137, true, (8237/50000)⟩⟩, ⟨.polynomial 51, [18, 91, 74, 23, 17, 92, 62], ⟨479, true, (112659/1000000)⟩⟩, ⟨.polynomial 52, [16, 92, 42, 93, 75, 23, 63], ⟨789, true, (13781/125000)⟩⟩, ⟨.polynomial 8, [85, 23, 71, 47, 9, 90, 57], ⟨46, true, (163377/1000000)⟩⟩, ⟨.polynomial 53, [78, 46, 24, 89, 27, 84, 58], ⟨36, true, (56983/500000)⟩⟩, ⟨.polynomial 54, [16, 90, 79, 23, 20, 85, 59], ⟨136, true, (119323/1000000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (119323/1000000)⟩, ⟨36, true, (56983/500000)⟩, ⟨46, true, (163377/1000000)⟩, ⟨789, true, (13781/125000)⟩, ⟨479, true, (112659/1000000)⟩, ⟨137, true, (8237/50000)⟩, ⟨127, true, (34389/250000)⟩, ⟨18, true, (122551/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 67, [86, 36, 93, 35, 48, 82, 55], ⟨26, true, (151249/1000000)⟩⟩, ⟨.polynomial 55, [9, 80, 77, 30, 96, 23, 59], ⟨47, true, (118643/1000000)⟩⟩, ⟨.polynomial 68, [90, 42, 76, 8, 49, 78, 64], ⟨178, true, (54467/500000)⟩⟩, ⟨.polynomial 57, [21, 84, 24, 78, 25, 73, 47], ⟨689, true, (149503/1000000)⟩⟩, ⟨.polynomial 17, [29, 21, 94, 84, 49, 46, 48], ⟨269, true, (272109/1000000)⟩⟩, ⟨.polynomial 69, [4, 98, 91], ⟨28, true, (337249/1000000)⟩⟩, ⟨.polynomial 19, [7, 8, 90], ⟨34, true, (370343/1000000)⟩⟩, ⟨.polynomial 58, [5, 104, 40], ⟨45, true, (143/400)⟩⟩]
def state67 : List Endpoint := [⟨45, true, (143/400)⟩, ⟨34, true, (370343/1000000)⟩, ⟨28, true, (337249/1000000)⟩, ⟨269, true, (272109/1000000)⟩, ⟨689, true, (149503/1000000)⟩, ⟨178, true, (54467/500000)⟩, ⟨47, true, (118643/1000000)⟩, ⟨26, true, (151249/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 59, [6, 100, 12], ⟨49, true, (162151/500000)⟩⟩, ⟨.polynomial 75, [23, 98, 93], ⟨234, true, (28353/100000)⟩⟩, ⟨.polynomial 62, [86, 14, 50], ⟨149, true, (330681/1000000)⟩⟩, ⟨.polynomial 70, [34, 70], ⟨357, true, (150193/1000000)⟩⟩, ⟨.polynomial 26, [2], ⟨123, true, (28353/100000)⟩⟩, ⟨.polynomial 27, [32], ⟨134, false, (668143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 100, 107, 13, 6, 25, 92], ⟨456, true, (157961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 101, 108, 14, 23, 105, 25], ⟨146, true, (189093/1000000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (189093/1000000)⟩, ⟨456, true, (157961/1000000)⟩, ⟨134, false, (668143/1000000)⟩, ⟨123, true, (28353/100000)⟩, ⟨357, true, (150193/1000000)⟩, ⟨149, true, (330681/1000000)⟩, ⟨234, true, (28353/100000)⟩, ⟨49, true, (162151/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨146, true, (189093/1000000)⟩, ⟨456, true, (157961/1000000)⟩, ⟨134, false, (668143/1000000)⟩, ⟨123, true, (28353/100000)⟩, ⟨357, true, (150193/1000000)⟩, ⟨149, true, (330681/1000000)⟩, ⟨234, true, (28353/100000)⟩, ⟨49, true, (162151/500000)⟩, ⟨34, true, (370343/1000000)⟩, ⟨28, true, (337249/1000000)⟩, ⟨269, true, (272109/1000000)⟩, ⟨689, true, (149503/1000000)⟩, ⟨178, true, (54467/500000)⟩, ⟨47, true, (118643/1000000)⟩, ⟨26, true, (151249/1000000)⟩, ⟨136, true, (119323/1000000)⟩, ⟨36, true, (56983/500000)⟩, ⟨46, true, (163377/1000000)⟩, ⟨789, true, (13781/125000)⟩, ⟨479, true, (112659/1000000)⟩, ⟨137, true, (8237/50000)⟩, ⟨127, true, (34389/250000)⟩, ⟨18, true, (122551/1000000)⟩, ⟨13, true, (3363/31250)⟩, ⟨249, true, (36947/100000)⟩, ⟨236, true, (9753/100000)⟩, ⟨239, true, (315363/1000000)⟩, ⟨145, true, (331857/1000000)⟩, ⟨347, true, (343411/1000000)⟩, ⟨69, true, (42471/125000)⟩, ⟨39, true, (9933/25000)⟩, ⟨25, true, (21163/62500)⟩, ⟨24, true, (108377/500000)⟩, ⟨457, true, (145857/1000000)⟩, ⟨237, true, (288439/1000000)⟩, ⟨347, false, (545291/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 30, 31, 35, 39, 42, 45, 47, 48, 49, 51, 53, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [49, 67, 74, 14, 7, 24, 55], ⟨469, true, (175043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 63, 75, 17, 14, 29, 37], ⟨467, true, (157493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [48, 35, 80, 15, 77, 7, 55], ⟨179, true, (25007/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [48, 68, 73, 28, 24, 23, 60], ⟨167, true, (109387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 15, 14, 71, 84, 26, 79], ⟨16, true, (51087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [7, 5, 20, 70, 45, 43], ⟨169, false, (143381/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [41, 4, 69, 71, 12, 40], ⟨236, true, (97549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [42, 5, 70, 72, 10, 78, 28], ⟨126, true, (228641/1000000)⟩⟩]
def state69 : List Endpoint := [⟨126, true, (228641/1000000)⟩, ⟨236, true, (97549/1000000)⟩, ⟨169, false, (143381/250000)⟩, ⟨16, true, (51087/500000)⟩, ⟨167, true, (109387/1000000)⟩, ⟨179, true, (25007/200000)⟩, ⟨467, true, (157493/1000000)⟩, ⟨469, true, (175043/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [43, 6, 71, 73, 10, 65], ⟨146, false, (424377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [48, 63, 66, 42, 41, 40, 89], ⟨27, true, (152679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 64, 67, 43, 51, 12], ⟨347, false, (34077/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [49, 8, 30, 68, 19, 34, 41], ⟨37, true, (211497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 9, 31, 69, 29, 7, 41], ⟨67, true, (76929/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [51, 10, 32, 70, 19, 16, 39], ⟨237, true, (288673/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 64, 11, 10, 41, 15, 72], ⟨457, true, (72947/500000)⟩⟩, ⟨.polynomial 29, [5, 93, 83], ⟨25, true, (338679/1000000)⟩⟩]
def state70 : List Endpoint := [⟨25, true, (338679/1000000)⟩, ⟨457, true, (72947/500000)⟩, ⟨237, true, (288673/1000000)⟩, ⟨67, true, (76929/500000)⟩, ⟨37, true, (211497/1000000)⟩, ⟨347, false, (34077/62500)⟩, ⟨27, true, (152679/1000000)⟩, ⟨146, false, (424377/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 65, [4, 94, 20], ⟨35, true, (45469/100000)⟩⟩, ⟨.polynomial 31, [5, 90, 77], ⟨39, true, (397497/1000000)⟩⟩, ⟨.polynomial 32, [31, 96, 3], ⟨45, true, (357537/1000000)⟩⟩, ⟨.polynomial 34, [6, 92, 69], ⟨69, true, (169929/500000)⟩⟩, ⟨.polynomial 76, [13, 90, 85], ⟨234, true, (283549/1000000)⟩⟩, ⟨.polynomial 35, [13, 88, 72], ⟨128, true, (414641/1000000)⟩⟩, ⟨.polynomial 36, [87, 85, 20], ⟨347, true, (343493/1000000)⟩⟩, ⟨.polynomial 37, [88, 84, 22], ⟨349, true, (361043/1000000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (361043/1000000)⟩, ⟨347, true, (343493/1000000)⟩, ⟨128, true, (414641/1000000)⟩, ⟨234, true, (283549/1000000)⟩, ⟨69, true, (169929/500000)⟩, ⟨45, true, (357537/1000000)⟩, ⟨39, true, (397497/1000000)⟩, ⟨35, true, (45469/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨349, true, (361043/1000000)⟩, ⟨347, true, (343493/1000000)⟩, ⟨128, true, (414641/1000000)⟩, ⟨234, true, (283549/1000000)⟩, ⟨69, true, (169929/500000)⟩, ⟨45, true, (357537/1000000)⟩, ⟨39, true, (397497/1000000)⟩, ⟨35, true, (45469/100000)⟩, ⟨25, true, (338679/1000000)⟩, ⟨457, true, (72947/500000)⟩, ⟨237, true, (288673/1000000)⟩, ⟨37, true, (211497/1000000)⟩, ⟨347, false, (34077/62500)⟩, ⟨146, false, (424377/1000000)⟩, ⟨167, true, (109387/1000000)⟩, ⟨179, true, (25007/200000)⟩, ⟨469, true, (175043/1000000)⟩, ⟨456, true, (157961/1000000)⟩, ⟨134, false, (668143/1000000)⟩, ⟨123, true, (28353/100000)⟩, ⟨28, true, (337249/1000000)⟩, ⟨178, true, (54467/500000)⟩, ⟨26, true, (151249/1000000)⟩, ⟨789, true, (13781/125000)⟩, ⟨479, true, (112659/1000000)⟩, ⟨137, true, (8237/50000)⟩, ⟨478, true, (32859/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 20, 21, 23, 25, 26, 27, 33, 36, 38, 42, 43, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 38, [25, 50, 15], ⟨139, true, (15311/40000)⟩⟩, ⟨.polynomial 41, [10, 48, 45], ⟨145, true, (165947/500000)⟩⟩, ⟨.polynomial 42, [49, 26, 17], ⟨149, true, (165347/500000)⟩⟩, ⟨.polynomial 43, [17, 18, 43], ⟨169, true, (163711/500000)⟩⟩, ⟨.polynomial 44, [25, 19, 27], ⟨189, true, (344217/1000000)⟩⟩, ⟨.polynomial 45, [8, 4, 24, 5, 23], ⟨239, true, (315653/1000000)⟩⟩, ⟨.polynomial 72, [9, 59, 16, 61, 18], ⟨236, true, (97603/1000000)⟩⟩, ⟨.polynomial 3, [10, 54, 68, 8, 25], ⟨247, true, (257661/1000000)⟩⟩]
def state72 : List Endpoint := [⟨247, true, (257661/1000000)⟩, ⟨236, true, (97603/1000000)⟩, ⟨239, true, (315653/1000000)⟩, ⟨189, true, (344217/1000000)⟩, ⟨169, true, (163711/500000)⟩, ⟨149, true, (165347/500000)⟩, ⟨145, true, (165947/500000)⟩, ⟨139, true, (15311/40000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 47, [11, 5, 69, 8, 26], ⟨249, true, (369683/1000000)⟩⟩, ⟨.polynomial 73, [70, 26, 69, 7, 22], ⟨245, true, (230709/1000000)⟩⟩, ⟨.polynomial 4, [71, 59, 69, 8, 44], ⟨148, true, (47851/250000)⟩⟩, ⟨.polynomial 48, [81, 10, 76, 30, 44], ⟨13, true, (53829/500000)⟩⟩, ⟨.polynomial 5, [82, 9, 77, 73, 45], ⟨14, true, (122007/1000000)⟩⟩, ⟨.polynomial 49, [83, 8, 78, 15, 46], ⟨18, true, (30653/250000)⟩⟩, ⟨.polynomial 6, [75, 82, 61, 22, 6, 83, 50], ⟨127, true, (6879/50000)⟩⟩, ⟨.polynomial 7, [71, 83, 62, 22, 16, 84, 51], ⟨137, true, (32957/200000)⟩⟩]
def state73 : List Endpoint := [⟨137, true, (32957/200000)⟩, ⟨127, true, (6879/50000)⟩, ⟨18, true, (30653/250000)⟩, ⟨14, true, (122007/1000000)⟩, ⟨13, true, (53829/500000)⟩, ⟨148, true, (47851/250000)⟩, ⟨245, true, (230709/1000000)⟩, ⟨249, true, (369683/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 51, [17, 83, 66, 21, 16, 84, 54], ⟨479, true, (11269/100000)⟩⟩, ⟨.polynomial 8, [76, 21, 62, 39, 8, 81, 49], ⟨46, true, (81727/500000)⟩⟩, ⟨.polynomial 53, [69, 38, 22, 80, 24, 75, 50], ⟨36, true, (5701/50000)⟩⟩, ⟨.polynomial 54, [15, 81, 70, 21, 18, 76, 51], ⟨136, true, (2387/20000)⟩⟩, ⟨.polynomial 67, [77, 31, 84, 30, 40, 73, 47], ⟨26, true, (151367/1000000)⟩⟩, ⟨.polynomial 55, [8, 71, 68, 27, 87, 21, 51], ⟨47, true, (59341/500000)⟩⟩, ⟨.polynomial 57, [19, 74, 21, 68, 22, 63, 40], ⟨689, true, (149563/1000000)⟩⟩, ⟨.polynomial 17, [26, 19, 84, 74, 42, 39, 41], ⟨269, true, (68077/250000)⟩⟩]
def state74 : List Endpoint := [⟨269, true, (68077/250000)⟩, ⟨689, true, (149563/1000000)⟩, ⟨47, true, (59341/500000)⟩, ⟨26, true, (151367/1000000)⟩, ⟨136, true, (2387/20000)⟩, ⟨36, true, (5701/50000)⟩, ⟨46, true, (81727/500000)⟩, ⟨479, true, (11269/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [3, 88, 81], ⟨28, true, (337367/1000000)⟩⟩, ⟨.polynomial 19, [6, 7, 80], ⟨34, true, (185237/500000)⟩⟩, ⟨.polynomial 58, [4, 94, 35], ⟨45, true, (44697/125000)⟩⟩, ⟨.polynomial 59, [5, 90, 10], ⟨49, true, (81093/250000)⟩⟩, ⟨.polynomial 75, [21, 88, 83], ⟨234, true, (283603/1000000)⟩⟩, ⟨.polynomial 62, [76, 12, 44], ⟨149, true, (13229/40000)⟩⟩, ⟨.polynomial 26, [1], ⟨123, true, (283603/1000000)⟩⟩, ⟨.polynomial 27, [29], ⟨134, false, (334053/500000)⟩⟩]
def state75 : List Endpoint := [⟨134, false, (334053/500000)⟩, ⟨123, true, (283603/1000000)⟩, ⟨149, true, (13229/40000)⟩, ⟨234, true, (283603/1000000)⟩, ⟨49, true, (81093/250000)⟩, ⟨45, true, (44697/125000)⟩, ⟨34, true, (185237/500000)⟩, ⟨28, true, (337367/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 89, 96, 11, 5, 22, 81], ⟨456, true, (157999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 90, 97, 12, 20, 94, 22], ⟨146, true, (189119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [73, 91, 98, 13, 6, 25, 79], ⟨469, true, (175089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 87, 99, 16, 13, 36, 61], ⟨467, true, (39383/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [72, 45, 104, 14, 101, 6, 79], ⟨179, true, (125041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [72, 92, 97, 30, 22, 21, 84], ⟨167, true, (109397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [70, 15, 14, 95, 108, 24, 103], ⟨16, true, (102199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [7, 5, 19, 94, 69, 67], ⟨169, false, (573513/1000000)⟩⟩]
def state76 : List Endpoint := [⟨169, false, (573513/1000000)⟩, ⟨16, true, (102199/1000000)⟩, ⟨167, true, (109397/1000000)⟩, ⟨179, true, (125041/1000000)⟩, ⟨467, true, (39383/250000)⟩, ⟨469, true, (175089/1000000)⟩, ⟨146, true, (189119/1000000)⟩, ⟨456, true, (157999/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨169, false, (573513/1000000)⟩, ⟨16, true, (102199/1000000)⟩, ⟨167, true, (109397/1000000)⟩, ⟨179, true, (125041/1000000)⟩, ⟨467, true, (39383/250000)⟩, ⟨469, true, (175089/1000000)⟩, ⟨456, true, (157999/1000000)⟩, ⟨134, false, (334053/500000)⟩, ⟨123, true, (283603/1000000)⟩, ⟨234, true, (283603/1000000)⟩, ⟨34, true, (185237/500000)⟩, ⟨28, true, (337367/1000000)⟩, ⟨47, true, (59341/500000)⟩, ⟨46, true, (81727/500000)⟩, ⟨479, true, (11269/100000)⟩, ⟨137, true, (32957/200000)⟩, ⟨13, true, (53829/500000)⟩, ⟨239, true, (315653/1000000)⟩, ⟨145, true, (165947/500000)⟩, ⟨69, true, (169929/500000)⟩, ⟨39, true, (397497/1000000)⟩, ⟨457, true, (72947/500000)⟩, ⟨237, true, (288673/1000000)⟩, ⟨347, false, (34077/62500)⟩, ⟨478, true, (32859/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 18, 22, 23, 24, 28, 34, 38, 44, 46, 49, 50, 52, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [23, 4, 47, 49, 9, 22], ⟨236, true, (24403/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [28, 41, 43, 22, 30, 8], ⟨347, false, (545207/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [28, 5, 16, 44, 12, 18, 22], ⟨37, true, (211583/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [29, 6, 17, 45, 16, 4, 22], ⟨67, true, (76953/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [30, 7, 18, 46, 13, 12, 21], ⟨237, true, (288781/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 41, 8, 7, 23, 11, 48], ⟨457, true, (14591/100000)⟩⟩, ⟨.polynomial 31, [3, 62, 50], ⟨39, true, (397583/1000000)⟩⟩, ⟨.polynomial 32, [19, 68, 1], ⟨45, true, (44699/125000)⟩⟩]
def state77 : List Endpoint := [⟨45, true, (44699/125000)⟩, ⟨39, true, (397583/1000000)⟩, ⟨457, true, (14591/100000)⟩, ⟨237, true, (288781/1000000)⟩, ⟨67, true, (76953/500000)⟩, ⟨37, true, (211583/1000000)⟩, ⟨347, false, (545207/1000000)⟩, ⟨236, true, (24403/250000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 34, [4, 64, 44], ⟨69, true, (169953/500000)⟩⟩, ⟨.polynomial 76, [8, 62, 58], ⟨234, true, (70903/250000)⟩⟩, ⟨.polynomial 36, [59, 57, 14], ⟨347, true, (85883/250000)⟩⟩, ⟨.polynomial 37, [60, 56, 16], ⟨349, true, (361089/1000000)⟩⟩, ⟨.polynomial 38, [27, 56, 15], ⟨139, true, (191413/500000)⟩⟩, ⟨.polynomial 41, [7, 55, 53], ⟨145, true, (33191/100000)⟩⟩, ⟨.polynomial 42, [56, 28, 17], ⟨149, true, (330731/1000000)⟩⟩, ⟨.polynomial 43, [17, 18, 51], ⟨169, true, (163719/500000)⟩⟩]
def state78 : List Endpoint := [⟨169, true, (163719/500000)⟩, ⟨149, true, (330731/1000000)⟩, ⟨145, true, (33191/100000)⟩, ⟨139, true, (191413/500000)⟩, ⟨349, true, (361089/1000000)⟩, ⟨347, true, (85883/250000)⟩, ⟨234, true, (70903/250000)⟩, ⟨69, true, (169953/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 45, [6, 3, 24, 4, 23], ⟨239, true, (78947/250000)⟩⟩, ⟨.polynomial 72, [7, 64, 12, 66, 15], ⟨236, true, (97637/1000000)⟩⟩, ⟨.polynomial 5, [80, 3, 76, 72, 49], ⟨14, true, (122013/1000000)⟩⟩, ⟨.polynomial 51, [8, 79, 63, 11, 7, 80, 54], ⟨479, true, (22541/200000)⟩⟩, ⟨.polynomial 53, [65, 31, 11, 75, 13, 70, 50], ⟨36, true, (114047/1000000)⟩⟩, ⟨.polynomial 67, [71, 18, 78, 16, 32, 68, 46], ⟨26, true, (151423/1000000)⟩⟩, ⟨.polynomial 55, [3, 66, 64, 15, 81, 10, 50], ⟨47, true, (118701/1000000)⟩⟩, ⟨.polynomial 77, [13, 25, 77, 70, 31, 27, 30], ⟨267, true, (43097/250000)⟩⟩]
def state79 : List Endpoint := [⟨267, true, (43097/250000)⟩, ⟨47, true, (118701/1000000)⟩, ⟨26, true, (151423/1000000)⟩, ⟨36, true, (114047/1000000)⟩, ⟨479, true, (22541/200000)⟩, ⟨14, true, (122013/1000000)⟩, ⟨236, true, (97637/1000000)⟩, ⟨239, true, (78947/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨267, true, (43097/250000)⟩, ⟨47, true, (118701/1000000)⟩, ⟨26, true, (151423/1000000)⟩, ⟨36, true, (114047/1000000)⟩, ⟨479, true, (22541/200000)⟩, ⟨236, true, (97637/1000000)⟩, ⟨239, true, (78947/250000)⟩, ⟨169, true, (163719/500000)⟩, ⟨149, true, (330731/1000000)⟩, ⟨145, true, (33191/100000)⟩, ⟨139, true, (191413/500000)⟩, ⟨349, true, (361089/1000000)⟩, ⟨347, true, (85883/250000)⟩, ⟨234, true, (70903/250000)⟩, ⟨457, true, (14591/100000)⟩, ⟨237, true, (288781/1000000)⟩, ⟨347, false, (545207/1000000)⟩, ⟨179, true, (125041/1000000)⟩, ⟨469, true, (175089/1000000)⟩, ⟨134, false, (334053/500000)⟩, ⟨123, true, (283603/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 22, 27, 29, 31, 32, 48, 50, 53, 56, 57, 58, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 57, [8, 34, 10, 30, 11, 27, 19], ⟨689, true, (14959/100000)⟩⟩, ⟨.polynomial 17, [14, 8, 43, 34, 21, 19, 20], ⟨269, true, (272399/1000000)⟩⟩, ⟨.polynomial 69, [4, 47, 40], ⟨28, true, (337423/1000000)⟩⟩, ⟨.polynomial 75, [8, 44, 40], ⟨234, true, (283637/1000000)⟩⟩, ⟨.polynomial 22, [42, 2, 3], ⟨289, true, (514989/1000000)⟩⟩, ⟨.polynomial 62, [36, 9, 22], ⟨149, true, (165373/500000)⟩⟩, ⟨.polynomial 70, [18, 29], ⟨357, true, (75123/500000)⟩⟩, ⟨.polynomial 26, [3], ⟨123, true, (283637/1000000)⟩⟩]
def state80 : List Endpoint := [⟨123, true, (283637/1000000)⟩, ⟨357, true, (75123/500000)⟩, ⟨149, true, (165373/500000)⟩, ⟨289, true, (514989/1000000)⟩, ⟨234, true, (283637/1000000)⟩, ⟨28, true, (337423/1000000)⟩, ⟨269, true, (272399/1000000)⟩, ⟨689, true, (14959/100000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 27, [17], ⟨134, false, (66809/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [35, 43, 54, 12, 10, 21, 30], ⟨467, true, (157551/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [35, 24, 57, 11, 56, 4, 39], ⟨179, true, (31261/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 48, 52, 16, 50, 4, 25], ⟨567, true, (108893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [28, 2, 47, 49, 8, 27], ⟨236, true, (97641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [35, 2, 17, 44, 9, 5, 19], ⟨237, true, (288831/1000000)⟩⟩]
def state81 : List Endpoint := [⟨237, true, (288831/1000000)⟩, ⟨236, true, (97641/1000000)⟩, ⟨567, true, (108893/1000000)⟩, ⟨179, true, (31261/250000)⟩, ⟨467, true, (157551/1000000)⟩, ⟨134, false, (66809/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-283637/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-514989/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-165373/500000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-97641/1000000),[])]
def factor5 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-288831/1000000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-85883/250000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-43097/250000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-108893/1000000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-75123/500000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-272399/1000000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor20 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-337423/1000000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor36 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((66809/100000),[])]
def factor37 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((66809/100000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation40
def factor40 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (283637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((283637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (514989/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((514989/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (165373/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((165373/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (97641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((97641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (288831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((288831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (85883/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((85883/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (43097/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((43097/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (108893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((108893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (75123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((75123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (272399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((272399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (337423/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((337423/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨134, false, (66809/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((66809/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (33191/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((33191/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation40.terms (by simpa [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((151251/1000000),(567583/1000000)), ((132571/1000000),(410217/1000000)), ((529671/1000000),(860279/1000000)), ((537819/1000000),(395501/500000)), ((266971/500000),(860279/1000000)), ((537819/1000000),(21319/25000)), ((415893/1000000),(422607/500000)), ((131649/1000000),(249491/500000)), ((139837/500000),(585399/1000000)), ((623389/1000000),(109331/125000)), ((361177/500000),1), ((7837/62500),(107463/200000)), ((132571/1000000),(31657/55000)), ((430489/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(109393/200000)), ((44711/100000),(220/251)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((233733/1000000),(220/251)), ((129671/1000000),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((319247/500000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((757313/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(55289/100000)⟩, ⟨0,2,true,(44711/100000)⟩, ⟨1,3,true,(441819/1000000)⟩, ⟨1,11,false,(558181/1000000)⟩, ⟨2,10,true,(319247/500000)⟩, ⟨3,13,true,(757313/1000000)⟩, ⟨4,7,true,(129671/1000000)⟩, ⟨5,1,false,(109393/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(109393/200000)), ((90607/200000),(220/251)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((359281/1000000),(220/251)), ((129671/1000000),(71819/125000)), ((140243/1000000),(185699/250000)), ((259929/500000),(220/251)), ((319247/500000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((757313/1000000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(90607/200000)⟩, ⟨6,8,false,(760581/1000000)⟩, ⟨7,6,true,(322661/1000000)⟩, ⟨8,8,false,(751377/1000000)⟩, ⟨9,9,true,(259929/500000)⟩, ⟨10,7,false,(71819/125000)⟩, ⟨11,6,true,(359281/1000000)⟩, ⟨12,8,false,(185699/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((90607/200000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((441819/1000000),(220/251)), ((6186/15625),(220/251)), ((129671/1000000),(71819/125000)), ((2243/15625),(627063/1000000)), ((259929/500000),(220/251)), ((319247/500000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((757313/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(726249/1000000)⟩, ⟨14,6,true,(6186/15625)⟩, ⟨15,8,true,(2243/15625)⟩, ⟨16,8,false,(627063/1000000)⟩, ⟨17,5,true,(441819/1000000)⟩, ⟨18,4,true,(441819/1000000)⟩, ⟨19,1,false,(470329/1000000)⟩, ⟨19,3,true,(529671/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((141397/1000000),(31657/55000)), ((126513/1000000),(470329/1000000)), ((90607/200000),(876411/1000000)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((441819/1000000),(107319/125000)), ((6186/15625),(220/251)), ((129671/1000000),(71819/125000)), ((2243/15625),(627063/1000000)), ((259929/500000),(220/251)), ((653177/1000000),1), ((124003/1000000),(111417/200000)), ((126513/1000000),(31657/55000)), ((757313/1000000),1)]
def cutGroup3 : List Cut := [⟨19,10,true,(653177/1000000)⟩, ⟨20,0,true,(141397/1000000)⟩, ⟨21,1,true,(126513/1000000)⟩, ⟨22,12,true,(126513/1000000)⟩, ⟨23,11,true,(124003/1000000)⟩, ⟨1,11,false,(111417/200000)⟩, ⟨24,2,false,(876411/1000000)⟩, ⟨3,5,false,(107319/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((141397/1000000),(31657/55000)), ((126513/1000000),(470329/1000000)), ((228021/500000),(876411/1000000)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((441819/1000000),(107319/125000)), ((6186/15625),(435383/500000)), ((26041/200000),(71819/125000)), ((32197/200000),(627063/1000000)), ((54743/100000),(875997/1000000)), ((653177/1000000),1), ((124003/1000000),(111417/200000)), ((126513/1000000),(31657/55000)), ((783679/1000000),1)]
def cutGroup4 : List Cut := [⟨3,13,true,(783679/1000000)⟩, ⟨4,7,true,(26041/200000)⟩, ⟨25,6,false,(876411/1000000)⟩, ⟨26,6,false,(435383/500000)⟩, ⟨5,2,true,(228021/500000)⟩, ⟨27,9,false,(875997/1000000)⟩, ⟨9,9,true,(54743/100000)⟩, ⟨28,8,true,(32197/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((141397/1000000),(31657/55000)), ((126513/1000000),(470329/1000000)), ((228021/500000),(876411/1000000)), ((529671/1000000),(107319/125000)), ((441819/1000000),(876411/1000000)), ((529671/1000000),(107319/125000)), ((6233/15625),(435383/500000)), ((26041/200000),(27659/50000)), ((168143/1000000),(618729/1000000)), ((54743/100000),(875997/1000000)), ((653177/1000000),1), ((7751/62500),(111417/200000)), ((126513/1000000),(31657/55000)), ((783679/1000000),1)]
def cutGroup5 : List Cut := [⟨10,7,false,(27659/50000)⟩, ⟨14,6,true,(6233/15625)⟩, ⟨15,8,true,(168143/1000000)⟩, ⟨16,8,false,(618729/1000000)⟩, ⟨17,3,false,(107319/125000)⟩, ⟨17,5,true,(529671/1000000)⟩, ⟨29,4,false,(876411/1000000)⟩, ⟨30,11,true,(7751/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((141397/1000000),(287037/500000)), ((129679/1000000),(229369/500000)), ((228021/500000),(87339/100000)), ((266971/500000),(107319/125000)), ((529671/1000000),(87339/100000)), ((529671/1000000),(107319/125000)), ((6233/15625),(435383/500000)), ((26041/200000),(27659/50000)), ((168143/1000000),(618729/1000000)), ((54743/100000),(875997/1000000)), ((653177/1000000),1), ((7751/62500),(111417/200000)), ((129679/1000000),(31657/55000)), ((783679/1000000),1)]
def cutGroup6 : List Cut := [⟨31,2,false,(87339/100000)⟩, ⟨32,4,false,(87339/100000)⟩, ⟨33,12,true,(129679/1000000)⟩, ⟨34,1,true,(129679/1000000)⟩, ⟨18,4,true,(529671/1000000)⟩, ⟨35,0,false,(287037/500000)⟩, ⟨19,1,false,(229369/500000)⟩, ⟨19,3,true,(266971/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((151251/1000000),(287037/500000)), ((26297/200000),(229369/500000)), ((461851/1000000),(873159/1000000)), ((266971/500000),(107319/125000)), ((529671/1000000),(87339/100000)), ((529671/1000000),(107319/125000)), ((6233/15625),(435383/500000)), ((26041/200000),(27659/50000)), ((168143/1000000),(618729/1000000)), ((54743/100000),(875997/1000000)), ((670941/1000000),1), ((15669/125000),(107463/200000)), ((26297/200000),(31657/55000)), ((783679/1000000),1)]
def cutGroup7 : List Cut := [⟨19,10,true,(670941/1000000)⟩, ⟨20,0,true,(151251/1000000)⟩, ⟨21,1,true,(26297/200000)⟩, ⟨22,12,true,(26297/200000)⟩, ⟨23,11,true,(15669/125000)⟩, ⟨0,2,true,(461851/1000000)⟩, ⟨1,11,false,(107463/200000)⟩, ⟨24,2,false,(873159/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((151251/1000000),(287037/500000)), ((26297/200000),(229369/500000)), ((461851/1000000),(873159/1000000)), ((266971/500000),(395501/500000)), ((529671/1000000),(87339/100000)), ((529671/1000000),(21319/25000)), ((6233/15625),(422607/500000)), ((131649/1000000),(27659/50000)), ((168143/1000000),(618729/1000000)), ((54743/100000),(109331/125000)), ((670941/1000000),1), ((15669/125000),(107463/200000)), ((26297/200000),(31657/55000)), ((430489/500000),1)]
def cutGroup8 : List Cut := [⟨36,3,false,(12959/15625)⟩, ⟨37,3,false,(395501/500000)⟩, ⟨3,5,false,(21319/25000)⟩, ⟨3,13,true,(430489/500000)⟩, ⟨4,7,true,(131649/1000000)⟩, ⟨25,6,false,(860287/1000000)⟩, ⟨26,6,false,(422607/500000)⟩, ⟨27,9,false,(109331/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((151251/1000000),(287037/500000)), ((26297/200000),(229369/500000)), ((529671/1000000),(873159/1000000)), ((266971/500000),(395501/500000)), ((529671/1000000),(873159/1000000)), ((266971/500000),(21319/25000)), ((100971/250000),(422607/500000)), ((131649/1000000),(249491/500000)), ((139837/500000),(594653/1000000)), ((623389/1000000),(109331/125000)), ((670941/1000000),1), ((15669/125000),(107463/200000)), ((26297/200000),(31657/55000)), ((430489/500000),1)]
def cutGroup9 : List Cut := [⟨9,9,true,(623389/1000000)⟩, ⟨28,8,true,(139837/500000)⟩, ⟨10,7,false,(249491/500000)⟩, ⟨14,6,true,(100971/250000)⟩, ⟨16,8,false,(594653/1000000)⟩, ⟨17,5,true,(266971/500000)⟩, ⟨29,2,true,(529671/1000000)⟩, ⟨29,4,false,(873159/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((151251/1000000),(567583/1000000)), ((132571/1000000),(410217/1000000)), ((529671/1000000),(860279/1000000)), ((266971/500000),(395501/500000)), ((266971/500000),(860279/1000000)), ((266971/500000),(21319/25000)), ((100971/250000),(422607/500000)), ((131649/1000000),(249491/500000)), ((139837/500000),(594653/1000000)), ((623389/1000000),(109331/125000)), ((670941/1000000),1), ((7837/62500),(107463/200000)), ((132571/1000000),(31657/55000)), ((430489/500000),1)]
def cutGroup10 : List Cut := [⟨30,11,true,(7837/62500)⟩, ⟨31,2,false,(860279/1000000)⟩, ⟨32,4,false,(860279/1000000)⟩, ⟨33,12,true,(132571/1000000)⟩, ⟨34,1,true,(132571/1000000)⟩, ⟨18,4,true,(266971/500000)⟩, ⟨35,0,false,(567583/1000000)⟩, ⟨19,1,false,(410217/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,3,true,(537819/1000000)⟩, ⟨19,10,true,(361177/500000)⟩, ⟨38,6,true,(415893/1000000)⟩, ⟨39,8,false,(585399/1000000)⟩, ⟨40,5,true,(537819/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,4) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23537128471/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((74983259181/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1045251349921/11000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12194214989/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7302313729/40000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-57057318477/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-144402916733/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((38813578289/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-100454855963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((53065505581/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-365769898457/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1336680177/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb20 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,0,4) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht12 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (3,9,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb22 := (Bracket.fact (3,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨389, false, (1367393573/2000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨135, false, (860279/1000000)⟩, ⟨134, false, (410024289191/500000000000)⟩, ⟨345, false, (468031975051/1000000000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨248, false, (57736941669/100000000000)⟩, ⟨247, false, (135916050327/200000000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨234, false, (71952310427/125000000000)⟩, ⟨89, false, (47499813363/55000000000)⟩, ⟨49, false, (99687661709/125000000000)⟩, ⟨45, false, (40146506809/62500000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨34, false, (759785673901/1000000000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531968024949/1000000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨345, true, (139721/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (348435949849/1000000000000)⟩, ⟨249, true, (518356143061/1375000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨245, true, (58445764469/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (23537128471/125000000000)⟩, ⟨35, true, (530316993021/1000000000000)⟩, ⟨29, true, (57070357219/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (26223194743/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (462181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((462181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (462181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((462181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (1367393573/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((1367393573/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (29362090673/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((29362090673/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (860279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((860279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (410024289191/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((410024289191/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (468031975051/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((468031975051/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (867429/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((867429/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (151589213147/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((151589213147/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (162188228181/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((162188228181/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51068767973/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51068767973/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (57736941669/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((57736941669/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (135916050327/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((135916050327/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (651564050151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((651564050151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (71952310427/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((71952310427/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (47499813363/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((47499813363/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (99687661709/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((99687661709/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (40146506809/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((40146506809/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (8989400932081/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((8989400932081/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (137887729543/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((137887729543/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (860279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((860279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (759785673901/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((759785673901/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5544827855579/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5544827855579/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (140892585243/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((140892585243/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (332832270073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((332832270073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (659233271923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((659233271923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (531968024949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-531968024949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (537819/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-537819/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (139721/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-139721/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (348435949849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-348435949849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (518356143061/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-518356143061/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (537819/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-537819/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (58445764469/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-58445764469/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (23537128471/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23537128471/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (530316993021/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-530316993021/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (57070357219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-57070357219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (26223194743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-26223194743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 2 6 8
def clause : Clause := [[(-1,[26, 489]), (-1,[268, 49]), (-1,[68, 249]), (1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,7,4,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,4,7,8,9⟩
def clause : Clause := [[(-1,[147, 189]), (-1,[148, 179]), (1,[149, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(1,[28, 168]), (-1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 9 4 1 6 8
def clause : Clause := [[(1,[146, 789]), (-1,[168, 479]), (-1,[468, 179]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(-1,[245, 367]), (-1,[456, 237]), (1,[256, 347]), (-1,[246, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,6,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 71, 54], ⟨25, true, (72723/250000)⟩⟩, ⟨.polynomial 1, [25, 68, 54], ⟨26, false, (377571/1000000)⟩⟩, ⟨.polynomial 2, [77, 67, 43], ⟨39, true, (374297/1000000)⟩⟩, ⟨.polynomial 3, [84, 67, 81, 71, 26], ⟨18, true, (25737/250000)⟩⟩, ⟨.polynomial 4, [86, 63, 85, 67, 30], ⟨123, true, (115231/1000000)⟩⟩, ⟨.polynomial 5, [86, 62, 83, 64, 15], ⟨24, true, (217029/1000000)⟩⟩, ⟨.polynomial 6, [88, 58, 82, 69, 28], ⟨235, true, (211839/1000000)⟩⟩, ⟨.polynomial 7, [89, 54, 4, 70, 29], ⟨239, true, (34319/200000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (34319/200000)⟩, ⟨235, true, (211839/1000000)⟩, ⟨24, true, (217029/1000000)⟩, ⟨123, true, (115231/1000000)⟩, ⟨18, true, (25737/250000)⟩, ⟨39, true, (374297/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨25, true, (72723/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 47, 81, 65, 22], ⟨48, true, (30089/200000)⟩⟩, ⟨.polynomial 9, [68, 48, 66, 49, 23], ⟨148, true, (24529/125000)⟩⟩, ⟨.polynomial 10, [49, 46, 48, 0, 11], ⟨489, true, (47813/500000)⟩⟩, ⟨.polynomial 11, [63, 44, 57, 49, 12], ⟨359, true, (135157/1000000)⟩⟩, ⟨.polynomial 12, [93, 48, 80, 71, 21], ⟨14, true, (137807/1000000)⟩⟩, ⟨.polynomial 13, [72, 47, 68, 50, 14], ⟨127, true, (44583/250000)⟩⟩, ⟨.polynomial 14, [65, 48, 60, 51, 15], ⟨137, true, (107631/500000)⟩⟩, ⟨.polynomial 15, [75, 89, 54, 97, 72, 91, 37], ⟨258, true, (291967/1000000)⟩⟩]
def state1 : List Endpoint := [⟨258, true, (291967/1000000)⟩, ⟨137, true, (107631/500000)⟩, ⟨127, true, (44583/250000)⟩, ⟨14, true, (137807/1000000)⟩, ⟨359, true, (135157/1000000)⟩, ⟨489, true, (47813/500000)⟩, ⟨148, true, (24529/125000)⟩, ⟨48, true, (30089/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 82, 5, 96, 72, 83, 24], ⟨46, true, (140407/1000000)⟩⟩, ⟨.polynomial 17, [60, 95, 83, 78, 14, 70, 25], ⟨36, true, (49977/500000)⟩⟩, ⟨.polynomial 18, [77, 63, 55, 80, 4, 68, 31], ⟨136, true, (110731/1000000)⟩⟩, ⟨.polynomial 19, [59, 60, 52, 68, 57, 4, 19], ⟨357, true, (31119/200000)⟩⟩, ⟨.polynomial 20, [73, 17, 87, 12, 98, 63, 22], ⟨26, true, (56103/500000)⟩⟩, ⟨.polynomial 21, [8, 62, 58, 18, 90, 68, 24], ⟨47, true, (106627/1000000)⟩⟩, ⟨.polynomial 22, [62, 63, 56, 69, 59, 10, 25], ⟨457, true, (3737/40000)⟩⟩, ⟨.polynomial 23, [22, 60, 77, 10, 94, 82, 24], ⟨27, true, (97241/500000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (97241/500000)⟩, ⟨457, true, (3737/40000)⟩, ⟨47, true, (106627/1000000)⟩, ⟨26, true, (56103/500000)⟩, ⟨357, true, (31119/200000)⟩, ⟨136, true, (110731/1000000)⟩, ⟨36, true, (49977/500000)⟩, ⟨46, true, (140407/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 61, 4, 11, 95, 75, 25], ⟨37, true, (261323/1000000)⟩⟩, ⟨.polynomial 25, [0, 15, 67, 12, 99, 62, 31], ⟨78, true, (70529/500000)⟩⟩, ⟨.polynomial 26, [97, 62, 58, 13, 96, 63, 27], ⟨79, true, (102583/1000000)⟩⟩, ⟨.polynomial 27, [59, 78, 68, 67, 15, 64, 27], ⟨357, true, (47889/250000)⟩⟩, ⟨.polynomial 28, [55, 68, 59, 65, 60, 18, 28], ⟨578, true, (114339/1000000)⟩⟩, ⟨.polynomial 29, [8, 18, 82, 101, 96, 85, 53], ⟨469, true, (127289/1000000)⟩⟩, ⟨.polynomial 30, [69, 16, 14, 67, 87, 64, 44], ⟨178, true, (2139/20000)⟩⟩, ⟨.polynomial 31, [90, 98, 18, 84, 112, 66, 57], ⟨168, true, (6777/62500)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (6777/62500)⟩, ⟨178, true, (2139/20000)⟩, ⟨469, true, (127289/1000000)⟩, ⟨578, true, (114339/1000000)⟩, ⟨357, true, (47889/250000)⟩, ⟨79, true, (102583/1000000)⟩, ⟨78, true, (70529/500000)⟩, ⟨37, true, (261323/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 99, 105, 76, 108, 67, 54], ⟨568, true, (23233/200000)⟩⟩, ⟨.polynomial 33, [80, 100, 105, 77, 30, 68, 55], ⟨689, true, (22823/200000)⟩⟩, ⟨.polynomial 34, [97, 64, 93, 77, 29, 4, 40], ⟨269, true, (173801/1000000)⟩⟩, ⟨.polynomial 35, [87, 64, 75, 76, 86, 67, 40], ⟨479, true, (51703/500000)⟩⟩, ⟨.polynomial 36, [12, 107, 90], ⟨25, true, (190241/500000)⟩⟩, ⟨.polynomial 37, [16, 104, 90], ⟨28, true, (149103/500000)⟩⟩, ⟨.polynomial 38, [13, 109, 10], ⟨35, true, (545879/1000000)⟩⟩, ⟨.polynomial 39, [21, 106, 83], ⟨38, true, (142977/500000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (142977/500000)⟩, ⟨35, true, (545879/1000000)⟩, ⟨28, true, (149103/500000)⟩, ⟨25, true, (190241/500000)⟩, ⟨479, true, (51703/500000)⟩, ⟨269, true, (173801/1000000)⟩, ⟨689, true, (22823/200000)⟩, ⟨568, true, (23233/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [15, 13, 81], ⟨39, true, (228453/500000)⟩⟩, ⟨.polynomial 41, [19, 112, 18], ⟨45, true, (73263/250000)⟩⟩, ⟨.polynomial 42, [20, 15, 6], ⟨49, true, (39077/125000)⟩⟩, ⟨.polynomial 43, [17, 16, 70], ⟨89, true, (336641/1000000)⟩⟩, ⟨.polynomial 44, [98, 30, 78], ⟨125, true, (91083/250000)⟩⟩, ⟨.polynomial 45, [98, 10, 11], ⟨289, true, (95229/250000)⟩⟩, ⟨.polynomial 46, [31, 87, 75], ⟨139, true, (200631/500000)⟩⟩, ⟨.polynomial 47, [91, 90, 13], ⟨389, true, (60023/200000)⟩⟩]
def state5 : List Endpoint := [⟨389, true, (60023/200000)⟩, ⟨139, true, (200631/500000)⟩, ⟨289, true, (95229/250000)⟩, ⟨125, true, (91083/250000)⟩, ⟨89, true, (336641/1000000)⟩, ⟨49, true, (39077/125000)⟩, ⟨45, true, (73263/250000)⟩, ⟨39, true, (228453/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨389, true, (60023/200000)⟩, ⟨139, true, (200631/500000)⟩, ⟨289, true, (95229/250000)⟩, ⟨125, true, (91083/250000)⟩, ⟨89, true, (336641/1000000)⟩, ⟨49, true, (39077/125000)⟩, ⟨45, true, (73263/250000)⟩, ⟨39, true, (228453/500000)⟩, ⟨38, true, (142977/500000)⟩, ⟨35, true, (545879/1000000)⟩, ⟨28, true, (149103/500000)⟩, ⟨25, true, (190241/500000)⟩, ⟨479, true, (51703/500000)⟩, ⟨568, true, (23233/200000)⟩, ⟨168, true, (6777/62500)⟩, ⟨178, true, (2139/20000)⟩, ⟨578, true, (114339/1000000)⟩, ⟨357, true, (47889/250000)⟩, ⟨79, true, (102583/1000000)⟩, ⟨37, true, (261323/1000000)⟩, ⟨27, true, (97241/500000)⟩, ⟨457, true, (3737/40000)⟩, ⟨47, true, (106627/1000000)⟩, ⟨26, true, (56103/500000)⟩, ⟨136, true, (110731/1000000)⟩, ⟨36, true, (49977/500000)⟩, ⟨46, true, (140407/1000000)⟩, ⟨137, true, (107631/500000)⟩, ⟨127, true, (44583/250000)⟩, ⟨14, true, (137807/1000000)⟩, ⟨489, true, (47813/500000)⟩, ⟨148, true, (24529/125000)⟩, ⟨48, true, (30089/200000)⟩, ⟨235, true, (211839/1000000)⟩, ⟨18, true, (25737/250000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨135, false, (860279/1000000)⟩, ⟨345, false, (468031975051/1000000000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨248, false, (57736941669/100000000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨234, false, (71952310427/125000000000)⟩, ⟨89, false, (47499813363/55000000000)⟩, ⟨49, false, (99687661709/125000000000)⟩, ⟨45, false, (40146506809/62500000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨34, false, (759785673901/1000000000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨345, true, (139721/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (518356143061/1375000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨245, true, (58445764469/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨29, true, (57070357219/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 44, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 89, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 115, 116, 117, 118, 119, 125, 129, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 68, 66], ⟨145, true, (11177/40000)⟩⟩, ⟨.polynomial 49, [67, 17, 16], ⟨158, true, (314289/1000000)⟩⟩, ⟨.polynomial 50, [17, 64, 62], ⟨189, true, (5859/20000)⟩⟩, ⟨.polynomial 51, [23, 38], ⟨67, true, (61351/500000)⟩⟩, ⟨.polynomial 52, [93], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 53, [4], ⟨134, false, (28823/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [64, 87, 100, 26, 38, 89, 76], ⟨478, true, (127011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [64, 87, 97, 30, 63, 56], ⟨69, false, (661783/1000000)⟩⟩]
def state6 : List Endpoint := [⟨69, false, (661783/1000000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨134, false, (28823/40000)⟩, ⟨123, true, (279/1000)⟩, ⟨67, true, (61351/500000)⟩, ⟨189, true, (5859/20000)⟩, ⟨158, true, (314289/1000000)⟩, ⟨145, true, (11177/40000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [65, 88, 98, 31, 103, 50], ⟨269, false, (562309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 89, 99, 32, 15, 95, 79], ⟨456, true, (37311/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 90, 100, 33, 15, 92, 40], ⟨469, true, (177863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [68, 91, 101, 34, 15, 13], ⟨689, true, (11841/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [66, 29, 106, 31, 71, 101, 59], ⟨247, false, (555477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [67, 30, 107, 32, 68, 54], ⟨347, false, (23561/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [68, 31, 108, 33, 67, 53], ⟨378, false, (467091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 32, 109, 34, 106, 16, 80], ⟨179, true, (31581/250000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (31581/250000)⟩, ⟨378, false, (467091/1000000)⟩, ⟨347, false, (23561/40000)⟩, ⟨247, false, (555477/1000000)⟩, ⟨689, true, (11841/100000)⟩, ⟨469, true, (177863/1000000)⟩, ⟨456, true, (37311/250000)⟩, ⟨269, false, (562309/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 89, 106, 41, 45, 94, 47], ⟨146, true, (215843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 90, 107, 42, 39, 93, 10], ⟨467, true, (27877/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [70, 89, 36, 37, 24, 97, 87], ⟨457, true, (12163/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 0, 113, 41, 109, 86, 32], ⟨678, true, (19369/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [12, 81, 38, 16, 26, 10, 89], ⟨457, true, (129831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 98, 105, 109, 32, 30, 27], ⟨56, true, (13921/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [70, 99, 106, 110, 50, 49, 90], ⟨167, true, (126539/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [69, 90, 103, 107, 119, 52, 57], ⟨16, true, (101819/1000000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (101819/1000000)⟩, ⟨167, true, (126539/1000000)⟩, ⟨56, true, (13921/40000)⟩, ⟨457, true, (129831/1000000)⟩, ⟨678, true, (19369/200000)⟩, ⟨457, true, (12163/100000)⟩, ⟨467, true, (27877/200000)⟩, ⟨146, true, (215843/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [18, 7, 48, 101, 62, 60], ⟨169, false, (282969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 7, 99, 102, 20, 110, 53], ⟨126, true, (8091/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [64, 10, 97, 53, 26, 23], ⟨789, true, (94429/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 7, 100, 101, 124, 47, 37], ⟨26, true, (154063/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [13, 8, 101, 102, 47, 36], ⟨36, true, (21793/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [66, 95, 97, 8, 55, 7, 5], ⟨67, true, (1273/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [67, 96, 98, 9, 119, 63, 25], ⟨237, true, (244219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [68, 97, 99, 10, 116, 34], ⟨127, true, (18153/100000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (18153/100000)⟩, ⟨237, true, (244219/1000000)⟩, ⟨67, true, (1273/8000)⟩, ⟨36, true, (21793/200000)⟩, ⟨26, true, (154063/1000000)⟩, ⟨789, true, (94429/1000000)⟩, ⟨126, true, (8091/31250)⟩, ⟨169, false, (282969/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, true, (18153/100000)⟩, ⟨237, true, (244219/1000000)⟩, ⟨67, true, (1273/8000)⟩, ⟨36, true, (21793/200000)⟩, ⟨26, true, (154063/1000000)⟩, ⟨789, true, (94429/1000000)⟩, ⟨126, true, (8091/31250)⟩, ⟨169, false, (282969/500000)⟩, ⟨167, true, (126539/1000000)⟩, ⟨457, true, (129831/1000000)⟩, ⟨467, true, (27877/200000)⟩, ⟨146, true, (215843/1000000)⟩, ⟨179, true, (31581/250000)⟩, ⟨378, false, (467091/1000000)⟩, ⟨247, false, (555477/1000000)⟩, ⟨689, true, (11841/100000)⟩, ⟨469, true, (177863/1000000)⟩, ⟨456, true, (37311/250000)⟩, ⟨269, false, (562309/1000000)⟩, ⟨69, false, (661783/1000000)⟩, ⟨134, false, (28823/40000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (5859/20000)⟩, ⟨158, true, (314289/1000000)⟩, ⟨145, true, (11177/40000)⟩, ⟨139, true, (200631/500000)⟩, ⟨89, true, (336641/1000000)⟩, ⟨39, true, (228453/500000)⟩, ⟨35, true, (545879/1000000)⟩, ⟨25, true, (190241/500000)⟩, ⟨479, true, (51703/500000)⟩, ⟨568, true, (23233/200000)⟩, ⟨168, true, (6777/62500)⟩, ⟨357, true, (47889/250000)⟩, ⟨79, true, (102583/1000000)⟩, ⟨37, true, (261323/1000000)⟩, ⟨47, true, (106627/1000000)⟩, ⟨148, true, (24529/125000)⟩, ⟨48, true, (30089/200000)⟩, ⟨18, true, (25737/250000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨135, false, (860279/1000000)⟩, ⟨345, false, (468031975051/1000000000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨234, false, (71952310427/125000000000)⟩, ⟨49, false, (99687661709/125000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨345, true, (139721/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨245, true, (58445764469/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 33, 36, 39, 41, 43, 44, 45, 46, 49, 50, 51, 54, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 84, 85, 86, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 65, 67, 9, 46, 20], ⟨347, false, (104953/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [43, 66, 68, 10, 67, 32, 33], ⟨678, true, (25499/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 14, 32, 69, 40, 41, 28], ⟨78, true, (162953/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [44, 15, 33, 70, 79, 28], ⟨137, true, (227739/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [45, 16, 34, 71, 45], ⟨479, false, (242857/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [46, 17, 35, 72, 42, 27], ⟨178, true, (112581/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 67, 18, 14, 30, 23, 74], ⟨457, true, (136189/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [14, 68, 19, 15, 30, 38, 69], ⟨578, true, (67267/500000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (67267/500000)⟩, ⟨457, true, (136189/1000000)⟩, ⟨178, true, (112581/1000000)⟩, ⟨479, false, (242857/1000000)⟩, ⟨137, true, (227739/1000000)⟩, ⟨78, true, (162953/1000000)⟩, ⟨678, true, (25499/250000)⟩, ⟨347, false, (104953/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [88, 66], ⟨48, true, (193989/1000000)⟩⟩, ⟨.polynomial 1, [13, 96, 87], ⟨28, true, (340063/1000000)⟩⟩, ⟨.polynomial 55, [13, 97, 82], ⟨38, true, (58993/200000)⟩⟩, ⟨.polynomial 56, [47, 102, 4], ⟨45, true, (41977/125000)⟩⟩, ⟨.polynomial 57, [103, 9, 4], ⟨58, true, (390487/1000000)⟩⟩, ⟨.polynomial 58, [15, 47, 74], ⟨69, true, (88677/250000)⟩⟩, ⟨.polynomial 59, [93, 14, 79], ⟨125, true, (36753/100000)⟩⟩, ⟨.polynomial 60, [21, 93, 47], ⟨128, true, (57543/125000)⟩⟩]
def state11 : List Endpoint := [⟨128, true, (57543/125000)⟩, ⟨125, true, (36753/100000)⟩, ⟨69, true, (88677/250000)⟩, ⟨58, true, (390487/1000000)⟩, ⟨45, true, (41977/125000)⟩, ⟨38, true, (58993/200000)⟩, ⟨28, true, (340063/1000000)⟩, ⟨48, true, (193989/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [91, 89, 26], ⟨347, true, (65077/200000)⟩⟩, ⟨.polynomial 62, [92, 88, 33], ⟨349, true, (363863/1000000)⟩⟩, ⟨.polynomial 63, [14, 88, 30], ⟨139, true, (447063/1000000)⟩⟩, ⟨.polynomial 64, [92, 91, 17], ⟨378, true, (71999/250000)⟩⟩, ⟨.polynomial 65, [92, 91, 35], ⟨389, true, (30441/100000)⟩⟩, ⟨.polynomial 66, [14, 88, 86], ⟨145, true, (322189/1000000)⟩⟩, ⟨.polynomial 67, [89, 52, 34], ⟨149, true, (32273/100000)⟩⟩, ⟨.polynomial 68, [31, 35, 84], ⟨169, true, (345863/1000000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (345863/1000000)⟩, ⟨149, true, (32273/100000)⟩, ⟨145, true, (322189/1000000)⟩, ⟨389, true, (30441/100000)⟩, ⟨378, true, (71999/250000)⟩, ⟨139, true, (447063/1000000)⟩, ⟨349, true, (363863/1000000)⟩, ⟨347, true, (65077/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [18, 36, 29], ⟨189, true, (166667/500000)⟩⟩, ⟨.polynomial 70, [111, 6, 46, 7, 45], ⟨239, true, (313983/1000000)⟩⟩, ⟨.polynomial 71, [112, 3, 108, 8, 46], ⟨249, true, (49567/125000)⟩⟩, ⟨.polynomial 9, [109, 96, 107, 5, 78], ⟨148, true, (107363/500000)⟩⟩, ⟨.polynomial 10, [97, 5, 96, 0, 70], ⟨489, true, (54073/500000)⟩⟩, ⟨.polynomial 72, [121, 10, 117, 50, 77], ⟨13, true, (24499/200000)⟩⟩, ⟨.polynomial 12, [122, 7, 118, 112, 78], ⟨14, true, (29037/200000)⟩⟩, ⟨.polynomial 73, [123, 6, 119, 15, 79], ⟨18, true, (133903/1000000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (133903/1000000)⟩, ⟨14, true, (29037/200000)⟩, ⟨13, true, (24499/200000)⟩, ⟨489, true, (54073/500000)⟩, ⟨148, true, (107363/500000)⟩, ⟨249, true, (49567/125000)⟩, ⟨239, true, (313983/1000000)⟩, ⟨189, true, (166667/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [1, 96, 120, 10, 73], ⟨15, true, (23511/250000)⟩⟩, ⟨.polynomial 13, [115, 98, 18, 100, 75], ⟨127, true, (91087/500000)⟩⟩, ⟨.polynomial 75, [110, 46, 15, 101, 75], ⟨137, true, (47391/200000)⟩⟩, ⟨.polynomial 76, [46, 47, 102, 11, 76], ⟨167, true, (128589/1000000)⟩⟩, ⟨.polynomial 77, [103, 11, 8, 48, 77], ⟨178, true, (62881/500000)⟩⟩, ⟨.polynomial 78, [19, 100, 107, 105, 32], ⟨359, true, (174951/1000000)⟩⟩, ⟨.polynomial 79, [18, 128, 17, 129, 108, 25, 94], ⟨789, true, (21251/200000)⟩⟩, ⟨.polynomial 16, [119, 25, 10, 43, 12, 126, 86], ⟨46, true, (175809/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (175809/1000000)⟩, ⟨789, true, (21251/200000)⟩, ⟨359, true, (174951/1000000)⟩, ⟨178, true, (62881/500000)⟩, ⟨167, true, (128589/1000000)⟩, ⟨137, true, (47391/200000)⟩, ⟨127, true, (91087/500000)⟩, ⟨15, true, (23511/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨46, true, (175809/1000000)⟩, ⟨789, true, (21251/200000)⟩, ⟨359, true, (174951/1000000)⟩, ⟨178, true, (62881/500000)⟩, ⟨167, true, (128589/1000000)⟩, ⟨137, true, (47391/200000)⟩, ⟨127, true, (91087/500000)⟩, ⟨15, true, (23511/250000)⟩, ⟨18, true, (133903/1000000)⟩, ⟨14, true, (29037/200000)⟩, ⟨13, true, (24499/200000)⟩, ⟨489, true, (54073/500000)⟩, ⟨148, true, (107363/500000)⟩, ⟨249, true, (49567/125000)⟩, ⟨239, true, (313983/1000000)⟩, ⟨149, true, (32273/100000)⟩, ⟨145, true, (322189/1000000)⟩, ⟨378, true, (71999/250000)⟩, ⟨139, true, (447063/1000000)⟩, ⟨349, true, (363863/1000000)⟩, ⟨347, true, (65077/200000)⟩, ⟨69, true, (88677/250000)⟩, ⟨45, true, (41977/125000)⟩, ⟨38, true, (58993/200000)⟩, ⟨28, true, (340063/1000000)⟩, ⟨48, true, (193989/1000000)⟩, ⟨457, true, (136189/1000000)⟩, ⟨479, false, (242857/1000000)⟩, ⟨347, false, (104953/200000)⟩, ⟨237, true, (244219/1000000)⟩, ⟨67, true, (1273/8000)⟩, ⟨179, true, (31581/250000)⟩, ⟨378, false, (467091/1000000)⟩, ⟨247, false, (555477/1000000)⟩, ⟨269, false, (562309/1000000)⟩, ⟨69, false, (661783/1000000)⟩, ⟨134, false, (28823/40000)⟩, ⟨123, true, (279/1000)⟩, ⟨39, true, (228453/500000)⟩, ⟨35, true, (545879/1000000)⟩, ⟨25, true, (190241/500000)⟩, ⟨357, true, (47889/250000)⟩, ⟨37, true, (261323/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨135, false, (860279/1000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨234, false, (71952310427/125000000000)⟩, ⟨49, false, (99687661709/125000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨345, true, (139721/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨245, true, (58445764469/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 26, 28, 29, 30, 31, 33, 35, 39, 41, 42, 52, 53, 54, 58, 59, 60, 61, 67, 68, 69, 73, 75, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [73, 24, 21, 86, 38, 80, 49], ⟨36, true, (4939/40000)⟩⟩, ⟨.polynomial 18, [85, 76, 70, 88, 7, 78, 34], ⟨136, true, (68057/500000)⟩⟩, ⟨.polynomial 80, [82, 44, 91, 31, 26, 77, 34], ⟨26, true, (168363/1000000)⟩⟩, ⟨.polynomial 21, [12, 75, 72, 41, 94, 22, 49], ⟨47, true, (130193/1000000)⟩⟩, ⟨.polynomial 23, [44, 73, 85, 13, 97, 88, 49], ⟨27, true, (106997/500000)⟩⟩, ⟨.polynomial 24, [44, 74, 46, 14, 98, 83, 50], ⟨37, true, (55647/200000)⟩⟩, ⟨.polynomial 25, [0, 18, 23, 15, 29, 75, 42], ⟨78, true, (2797/15625)⟩⟩, ⟨.polynomial 26, [100, 22, 72, 16, 99, 76, 52], ⟨79, true, (112867/1000000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (112867/1000000)⟩, ⟨78, true, (2797/15625)⟩, ⟨37, true, (55647/200000)⟩, ⟨27, true, (106997/500000)⟩, ⟨47, true, (130193/1000000)⟩, ⟨26, true, (168363/1000000)⟩, ⟨136, true, (68057/500000)⟩, ⟨36, true, (4939/40000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [73, 86, 80, 24, 10, 77, 52], ⟨357, true, (104127/500000)⟩⟩, ⟨.polynomial 81, [91, 102, 34, 90, 33, 35, 71], ⟨578, true, (68489/500000)⟩⟩, ⟨.polynomial 82, [95, 99, 32, 90, 50, 78, 72], ⟨568, true, (13403/100000)⟩⟩, ⟨.polynomial 31, [95, 100, 20, 91, 105, 79, 73], ⟨168, true, (109473/1000000)⟩⟩, ⟨.polynomial 83, [27, 86, 30, 80, 31, 0, 48], ⟨689, true, (154631/1000000)⟩⟩, ⟨.polynomial 35, [92, 44, 29, 85, 91, 78, 61], ⟨479, true, (113487/1000000)⟩⟩, ⟨.polynomial 36, [9, 107, 95], ⟨25, true, (199997/500000)⟩⟩, ⟨.polynomial 37, [12, 104, 95], ⟨28, true, (354363/1000000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (354363/1000000)⟩, ⟨25, true, (199997/500000)⟩, ⟨479, true, (113487/1000000)⟩, ⟨689, true, (154631/1000000)⟩, ⟨168, true, (109473/1000000)⟩, ⟨568, true, (13403/100000)⟩, ⟨578, true, (68489/500000)⟩, ⟨357, true, (104127/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [10, 109, 7], ⟨35, true, (579489/1000000)⟩⟩, ⟨.polynomial 40, [11, 9, 89], ⟨39, true, (242051/500000)⟩⟩, ⟨.polynomial 41, [14, 111, 44], ⟨45, true, (179691/500000)⟩⟩, ⟨.polynomial 42, [15, 11, 5], ⟨49, true, (356547/1000000)⟩⟩, ⟨.polynomial 43, [13, 12, 21], ⟨89, true, (39813/100000)⟩⟩, ⟨.polynomial 84, [49, 93, 48], ⟨349, false, (337311/500000)⟩⟩, ⟨.polynomial 46, [27, 94, 53], ⟨139, true, (456279/1000000)⟩⟩, ⟨.polynomial 47, [97, 96, 10], ⟨389, true, (340631/1000000)⟩⟩]
def state17 : List Endpoint := [⟨389, true, (340631/1000000)⟩, ⟨139, true, (456279/1000000)⟩, ⟨349, false, (337311/500000)⟩, ⟨89, true, (39813/100000)⟩, ⟨49, true, (356547/1000000)⟩, ⟨45, true, (179691/500000)⟩, ⟨39, true, (242051/500000)⟩, ⟨35, true, (579489/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 85, [93, 10, 55], ⟨149, true, (332811/1000000)⟩⟩, ⟨.polynomial 49, [92, 15, 28], ⟨158, true, (17787/50000)⟩⟩, ⟨.polynomial 86, [30, 57, 89], ⟨169, true, (347913/1000000)⟩⟩, ⟨.polynomial 50, [30, 58, 28], ⟨189, true, (358341/1000000)⟩⟩, ⟨.polynomial 87, [1, 62], ⟨129, true, (39169/250000)⟩⟩, ⟨.polynomial 53, [45], ⟨134, false, (677811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [91, 111, 123, 25, 55, 112, 101], ⟨478, true, (26619/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [91, 111, 120, 28, 12, 116, 102], ⟨456, true, (16019/100000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (16019/100000)⟩, ⟨478, true, (26619/200000)⟩, ⟨134, false, (677811/1000000)⟩, ⟨129, true, (39169/250000)⟩, ⟨189, true, (358341/1000000)⟩, ⟨169, true, (347913/1000000)⟩, ⟨158, true, (17787/50000)⟩, ⟨149, true, (332811/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 112, 121, 29, 41, 116, 44], ⟨146, true, (7211/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 113, 122, 30, 13, 46, 44], ⟨469, true, (98363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [92, 25, 127, 28, 91, 81], ⟨378, false, (116371/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 26, 128, 29, 125, 12, 101], ⟨179, true, (8267/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [93, 110, 125, 35, 32, 56, 5], ⟨467, true, (32751/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [92, 23, 29, 33, 126, 105, 24], ⟨678, true, (103061/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [73, 101, 30, 68, 19, 6, 108], ⟨457, true, (141893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [93, 116, 122, 126, 24, 22, 20], ⟨56, true, (80301/200000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (80301/200000)⟩, ⟨457, true, (141893/1000000)⟩, ⟨678, true, (103061/1000000)⟩, ⟨467, true, (32751/200000)⟩, ⟨179, true, (8267/62500)⟩, ⟨378, false, (116371/250000)⟩, ⟨469, true, (98363/500000)⟩, ⟨146, true, (7211/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨56, true, (80301/200000)⟩, ⟨457, true, (141893/1000000)⟩, ⟨678, true, (103061/1000000)⟩, ⟨467, true, (32751/200000)⟩, ⟨179, true, (8267/62500)⟩, ⟨378, false, (116371/250000)⟩, ⟨469, true, (98363/500000)⟩, ⟨146, true, (7211/31250)⟩, ⟨456, true, (16019/100000)⟩, ⟨134, false, (677811/1000000)⟩, ⟨129, true, (39169/250000)⟩, ⟨189, true, (358341/1000000)⟩, ⟨169, true, (347913/1000000)⟩, ⟨158, true, (17787/50000)⟩, ⟨149, true, (332811/1000000)⟩, ⟨389, true, (340631/1000000)⟩, ⟨139, true, (456279/1000000)⟩, ⟨349, false, (337311/500000)⟩, ⟨89, true, (39813/100000)⟩, ⟨39, true, (242051/500000)⟩, ⟨35, true, (579489/1000000)⟩, ⟨28, true, (354363/1000000)⟩, ⟨25, true, (199997/500000)⟩, ⟨689, true, (154631/1000000)⟩, ⟨168, true, (109473/1000000)⟩, ⟨568, true, (13403/100000)⟩, ⟨357, true, (104127/500000)⟩, ⟨79, true, (112867/1000000)⟩, ⟨37, true, (55647/200000)⟩, ⟨27, true, (106997/500000)⟩, ⟨47, true, (130193/1000000)⟩, ⟨136, true, (68057/500000)⟩, ⟨46, true, (175809/1000000)⟩, ⟨137, true, (47391/200000)⟩, ⟨15, true, (23511/250000)⟩, ⟨18, true, (133903/1000000)⟩, ⟨14, true, (29037/200000)⟩, ⟨13, true, (24499/200000)⟩, ⟨148, true, (107363/500000)⟩, ⟨239, true, (313983/1000000)⟩, ⟨145, true, (322189/1000000)⟩, ⟨349, true, (363863/1000000)⟩, ⟨48, true, (193989/1000000)⟩, ⟨347, false, (104953/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 31, 32, 34, 35, 36, 38, 40, 45, 47, 48, 49, 50, 52, 54, 56, 59, 65, 68, 77, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 126, 128, 129, 130, 131, 133, 134, 135] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [9, 7, 31, 76, 84, 44], ⟨236, true, (94307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 8, 32, 77, 49, 47], ⟨169, false, (549579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [45, 5, 76, 78, 39, 38, 89], ⟨16, true, (27863/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [46, 6, 77, 79, 80, 36], ⟨136, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [47, 7, 78, 80, 13, 72], ⟨146, false, (105271/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,9, false⟩, [53, 9, 76, 38, 46, 19], ⟨479, true, (114609/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [54, 10, 77, 39, 21, 17], ⟨789, true, (28399/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 9, 80, 81, 97, 36, 28], ⟨26, true, (169391/1000000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (169391/1000000)⟩, ⟨789, true, (28399/250000)⟩, ⟨479, true, (114609/1000000)⟩, ⟨146, false, (105271/250000)⟩, ⟨136, true, (137307/1000000)⟩, ⟨16, true, (27863/250000)⟩, ⟨169, false, (549579/1000000)⟩, ⟨236, true, (94307/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 74, 76, 9, 40, 8, 5], ⟨67, true, (91383/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 13, 3, 77, 51, 44, 27], ⟨78, true, (102133/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [56, 14, 4, 78, 94, 54, 49], ⟨237, true, (286039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [57, 15, 5, 79, 20, 28], ⟨347, false, (241593/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [58, 16, 6, 80, 89, 28], ⟨137, true, (245731/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [59, 17, 7, 81, 59], ⟨479, false, (236909/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [60, 18, 8, 82, 21, 26], ⟨167, true, (68023/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [61, 19, 9, 83, 53, 26], ⟨178, true, (133557/1000000)⟩⟩]
def state21 : List Endpoint := [⟨178, true, (133557/1000000)⟩, ⟨167, true, (68023/500000)⟩, ⟨479, false, (236909/1000000)⟩, ⟨137, true, (245731/1000000)⟩, ⟨347, false, (241593/500000)⟩, ⟨237, true, (286039/1000000)⟩, ⟨78, true, (102133/500000)⟩, ⟨67, true, (91383/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 20, 10, 84, 83, 40, 39], ⟨678, true, (54743/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 79, 21, 2, 57, 25, 86], ⟨457, true, (73977/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [16, 80, 22, 3, 31, 43, 81], ⟨578, true, (18417/125000)⟩⟩, ⟨.polynomial 1, [11, 104, 97], ⟨28, true, (355391/1000000)⟩⟩, ⟨.polynomial 56, [50, 108, 2], ⟨45, true, (371147/1000000)⟩⟩, ⟨.polynomial 57, [109, 11, 2], ⟨58, true, (222301/500000)⟩⟩, ⟨.polynomial 58, [13, 49, 84], ⟨69, true, (388633/1000000)⟩⟩, ⟨.polynomial 88, [13, 50, 16], ⟨89, true, (430729/1000000)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (430729/1000000)⟩, ⟨69, true, (388633/1000000)⟩, ⟨58, true, (222301/500000)⟩, ⟨45, true, (371147/1000000)⟩, ⟨28, true, (355391/1000000)⟩, ⟨578, true, (18417/125000)⟩, ⟨457, true, (73977/500000)⟩, ⟨678, true, (54743/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨89, true, (430729/1000000)⟩, ⟨69, true, (388633/1000000)⟩, ⟨58, true, (222301/500000)⟩, ⟨45, true, (371147/1000000)⟩, ⟨28, true, (355391/1000000)⟩, ⟨457, true, (73977/500000)⟩, ⟨678, true, (54743/500000)⟩, ⟨178, true, (133557/1000000)⟩, ⟨167, true, (68023/500000)⟩, ⟨479, false, (236909/1000000)⟩, ⟨137, true, (245731/1000000)⟩, ⟨347, false, (241593/500000)⟩, ⟨237, true, (286039/1000000)⟩, ⟨78, true, (102133/500000)⟩, ⟨67, true, (91383/500000)⟩, ⟨26, true, (169391/1000000)⟩, ⟨789, true, (28399/250000)⟩, ⟨479, true, (114609/1000000)⟩, ⟨146, false, (105271/250000)⟩, ⟨136, true, (137307/1000000)⟩, ⟨236, true, (94307/1000000)⟩, ⟨467, true, (32751/200000)⟩, ⟨179, true, (8267/62500)⟩, ⟨378, false, (116371/250000)⟩, ⟨469, true, (98363/500000)⟩, ⟨146, true, (7211/31250)⟩, ⟨456, true, (16019/100000)⟩, ⟨134, false, (677811/1000000)⟩, ⟨129, true, (39169/250000)⟩, ⟨389, true, (340631/1000000)⟩, ⟨39, true, (242051/500000)⟩, ⟨35, true, (579489/1000000)⟩, ⟨25, true, (199997/500000)⟩, ⟨168, true, (109473/1000000)⟩, ⟨357, true, (104127/500000)⟩, ⟨37, true, (55647/200000)⟩, ⟨15, true, (23511/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 28, 29, 30, 31, 32, 33, 34, 39, 43, 44, 46, 48, 50, 52, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 89, [20, 73, 68], ⟨234, true, (280307/1000000)⟩⟩, ⟨.polynomial 61, [69, 67, 22], ⟨347, true, (69951/200000)⟩⟩, ⟨.polynomial 62, [70, 66, 26], ⟨349, true, (191363/500000)⟩⟩, ⟨.polynomial 90, [37, 13, 61], ⟨135, true, (109397/200000)⟩⟩, ⟨.polynomial 91, [23, 69, 37], ⟨138, true, (16989/50000)⟩⟩, ⟨.polynomial 63, [15, 68, 27], ⟨139, true, (471003/1000000)⟩⟩, ⟨.polynomial 64, [72, 71, 12], ⟨378, true, (147743/500000)⟩⟩, ⟨.polynomial 66, [12, 67, 65], ⟨145, true, (166977/500000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (166977/500000)⟩, ⟨378, true, (147743/500000)⟩, ⟨139, true, (471003/1000000)⟩, ⟨138, true, (16989/50000)⟩, ⟨135, true, (109397/200000)⟩, ⟨349, true, (191363/500000)⟩, ⟨347, true, (69951/200000)⟩, ⟨234, true, (280307/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [48, 13, 68], ⟨157, false, (221227/1000000)⟩⟩, ⟨.polynomial 67, [69, 26, 31], ⟨149, true, (339881/1000000)⟩⟩, ⟨.polynomial 68, [18, 32, 65], ⟨169, true, (180659/500000)⟩⟩, ⟨.polynomial 69, [18, 33, 27], ⟨189, true, (15177/40000)⟩⟩, ⟨.polynomial 3, [92, 12, 16, 89, 63], ⟨18, true, (36259/250000)⟩⟩, ⟨.polynomial 5, [93, 85, 17, 87, 58], ⟨24, true, (66923/250000)⟩⟩, ⟨.polynomial 70, [13, 8, 51, 11, 41], ⟨239, true, (352319/1000000)⟩⟩, ⟨.polynomial 92, [14, 81, 27, 83, 26], ⟨236, true, (54503/500000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (54503/500000)⟩, ⟨239, true, (352319/1000000)⟩, ⟨24, true, (66923/250000)⟩, ⟨18, true, (36259/250000)⟩, ⟨189, true, (15177/40000)⟩, ⟨169, true, (180659/500000)⟩, ⟨149, true, (339881/1000000)⟩, ⟨157, false, (221227/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 93, [85, 82, 84, 26, 27], ⟨136, true, (150811/1000000)⟩⟩, ⟨.polynomial 8, [3, 79, 20, 89, 64], ⟨48, true, (197133/1000000)⟩⟩, ⟨.polynomial 71, [17, 8, 92, 15, 45], ⟨249, true, (111059/250000)⟩⟩, ⟨.polynomial 94, [93, 45, 92, 11, 37], ⟨245, true, (55671/200000)⟩⟩, ⟨.polynomial 9, [94, 82, 92, 12, 67], ⟨148, true, (54941/250000)⟩⟩, ⟨.polynomial 10, [83, 11, 82, 0, 61], ⟨489, true, (112611/1000000)⟩⟩, ⟨.polynomial 95, [25, 79, 58, 83, 62], ⟨59, true, (18721/200000)⟩⟩, ⟨.polynomial 72, [103, 17, 100, 60, 67], ⟨13, true, (63267/500000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (63267/500000)⟩, ⟨59, true, (18721/200000)⟩, ⟨489, true, (112611/1000000)⟩, ⟨148, true, (54941/250000)⟩, ⟨245, true, (55671/200000)⟩, ⟨249, true, (111059/250000)⟩, ⟨48, true, (197133/1000000)⟩, ⟨136, true, (150811/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 12, [104, 14, 101, 98, 68], ⟨14, true, (74039/500000)⟩⟩, ⟨.polynomial 74, [0, 82, 102, 17, 64], ⟨15, true, (48497/500000)⟩⟩, ⟨.polynomial 75, [95, 48, 20, 86, 65], ⟨137, true, (124347/500000)⟩⟩, ⟨.polynomial 76, [52, 49, 87, 16, 66], ⟨167, true, (138743/1000000)⟩⟩, ⟨.polynomial 77, [88, 16, 7, 50, 67], ⟨178, true, (69621/500000)⟩⟩, ⟨.polynomial 78, [26, 85, 92, 90, 38], ⟨359, true, (46687/250000)⟩⟩, ⟨.polynomial 96, [91, 18, 8, 87, 69], ⟨589, true, (99007/1000000)⟩⟩, ⟨.polynomial 97, [29, 8, 94, 34, 28, 110, 81], ⟨479, true, (119553/1000000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (119553/1000000)⟩, ⟨589, true, (99007/1000000)⟩, ⟨359, true, (46687/250000)⟩, ⟨178, true, (69621/500000)⟩, ⟨167, true, (138743/1000000)⟩, ⟨137, true, (124347/500000)⟩, ⟨15, true, (48497/500000)⟩, ⟨14, true, (74039/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [25, 9, 61, 111, 95, 34, 82], ⟨789, true, (58519/500000)⟩⟩, ⟨.polynomial 16, [105, 34, 11, 48, 14, 109, 76], ⟨46, true, (97309/500000)⟩⟩, ⟨.polynomial 17, [98, 38, 35, 109, 64, 104, 77], ⟨36, true, (131671/1000000)⟩⟩, ⟨.polynomial 98, [15, 18, 61, 72, 108, 31, 62], ⟨256, true, (5073/25000)⟩⟩, ⟨.polynomial 80, [106, 71, 112, 48, 40, 102, 59], ⟨26, true, (183741/1000000)⟩⟩, ⟨.polynomial 21, [12, 100, 97, 67, 115, 34, 78], ⟨47, true, (136791/1000000)⟩⟩, ⟨.polynomial 23, [70, 98, 109, 13, 117, 112, 78], ⟨27, true, (109251/500000)⟩⟩, ⟨.polynomial 24, [70, 99, 73, 14, 118, 108, 79], ⟨37, true, (145773/500000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (145773/500000)⟩, ⟨27, true, (109251/500000)⟩, ⟨47, true, (136791/1000000)⟩, ⟨26, true, (183741/1000000)⟩, ⟨256, true, (5073/25000)⟩, ⟨36, true, (131671/1000000)⟩, ⟨46, true, (97309/500000)⟩, ⟨789, true, (58519/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (145773/500000)⟩, ⟨27, true, (109251/500000)⟩, ⟨47, true, (136791/1000000)⟩, ⟨26, true, (183741/1000000)⟩, ⟨256, true, (5073/25000)⟩, ⟨36, true, (131671/1000000)⟩, ⟨46, true, (97309/500000)⟩, ⟨789, true, (58519/500000)⟩, ⟨479, true, (119553/1000000)⟩, ⟨589, true, (99007/1000000)⟩, ⟨359, true, (46687/250000)⟩, ⟨178, true, (69621/500000)⟩, ⟨167, true, (138743/1000000)⟩, ⟨137, true, (124347/500000)⟩, ⟨15, true, (48497/500000)⟩, ⟨14, true, (74039/500000)⟩, ⟨13, true, (63267/500000)⟩, ⟨59, true, (18721/200000)⟩, ⟨489, true, (112611/1000000)⟩, ⟨148, true, (54941/250000)⟩, ⟨245, true, (55671/200000)⟩, ⟨249, true, (111059/250000)⟩, ⟨48, true, (197133/1000000)⟩, ⟨136, true, (150811/1000000)⟩, ⟨236, true, (54503/500000)⟩, ⟨239, true, (352319/1000000)⟩, ⟨18, true, (36259/250000)⟩, ⟨149, true, (339881/1000000)⟩, ⟨157, false, (221227/1000000)⟩, ⟨145, true, (166977/500000)⟩, ⟨139, true, (471003/1000000)⟩, ⟨138, true, (16989/50000)⟩, ⟨349, true, (191363/500000)⟩, ⟨347, true, (69951/200000)⟩, ⟨45, true, (371147/1000000)⟩, ⟨457, true, (73977/500000)⟩, ⟨479, false, (236909/1000000)⟩, ⟨347, false, (241593/500000)⟩, ⟨237, true, (286039/1000000)⟩, ⟨78, true, (102133/500000)⟩, ⟨67, true, (91383/500000)⟩, ⟨179, true, (8267/62500)⟩, ⟨134, false, (677811/1000000)⟩, ⟨129, true, (39169/250000)⟩, ⟨25, true, (199997/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 32, 34, 35, 37, 38, 43, 45, 49, 51, 52, 53, 54, 62, 67, 68, 72, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [85, 27, 63, 15, 17, 67, 47], ⟨79, true, (58511/500000)⟩⟩, ⟨.polynomial 27, [64, 77, 71, 30, 11, 68, 47], ⟨357, true, (42599/200000)⟩⟩, ⟨.polynomial 99, [88, 65, 45, 87, 85, 80, 30], ⟨29, true, (28811/200000)⟩⟩, ⟨.polynomial 100, [22, 1, 34, 38, 77, 68, 45], ⟨578, true, (77993/500000)⟩⟩, ⟨.polynomial 82, [24, 86, 38, 81, 48, 70, 65], ⟨568, true, (29611/200000)⟩⟩, ⟨.polynomial 31, [86, 87, 20, 82, 91, 71, 66], ⟨168, true, (109881/1000000)⟩⟩, ⟨.polynomial 83, [33, 78, 36, 72, 38, 0, 48], ⟨689, true, (86651/500000)⟩⟩, ⟨.polynomial 36, [8, 92, 85], ⟨25, true, (202251/500000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (202251/500000)⟩, ⟨689, true, (86651/500000)⟩, ⟨168, true, (109881/1000000)⟩, ⟨568, true, (29611/200000)⟩, ⟨578, true, (77993/500000)⟩, ⟨29, true, (28811/200000)⟩, ⟨357, true, (42599/200000)⟩, ⟨79, true, (58511/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [11, 90, 85], ⟨28, true, (369741/1000000)⟩⟩, ⟨.polynomial 101, [14, 15, 84], ⟨34, true, (419289/1000000)⟩⟩, ⟨.polynomial 38, [10, 95, 8], ⟨35, true, (597541/1000000)⟩⟩, ⟨.polynomial 40, [11, 10, 81], ⟨39, true, (7837/15625)⟩⟩, ⟨.polynomial 41, [14, 97, 47], ⟨45, true, (75549/200000)⟩⟩, ⟨.polynomial 42, [15, 12, 21], ⟨49, true, (186683/500000)⟩⟩, ⟨.polynomial 102, [99, 53, 10], ⟨58, true, (113313/250000)⟩⟩, ⟨.polynomial 103, [55, 14, 77], ⟨69, true, (98197/250000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (98197/250000)⟩, ⟨58, true, (113313/250000)⟩, ⟨49, true, (186683/500000)⟩, ⟨45, true, (75549/200000)⟩, ⟨39, true, (7837/15625)⟩, ⟨35, true, (597541/1000000)⟩, ⟨34, true, (419289/1000000)⟩, ⟨28, true, (369741/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [55, 15, 23], ⟨89, true, (219163/500000)⟩⟩, ⟨.polynomial 104, [41, 97, 92], ⟨234, true, (147503/500000)⟩⟩, ⟨.polynomial 105, [22, 95, 13], ⟨258, true, (17759/40000)⟩⟩, ⟨.polynomial 84, [56, 89, 55], ⟨349, false, (125419/200000)⟩⟩, ⟨.polynomial 46, [33, 90, 61], ⟨139, true, (236983/500000)⟩⟩, ⟨.polynomial 47, [93, 92, 14], ⟨389, true, (179651/500000)⟩⟩, ⟨.polynomial 85, [89, 30, 63], ⟨149, true, (13793/40000)⟩⟩, ⟨.polynomial 49, [88, 19, 34], ⟨158, true, (97057/250000)⟩⟩]
def state30 : List Endpoint := [⟨158, true, (97057/250000)⟩, ⟨149, true, (13793/40000)⟩, ⟨389, true, (179651/500000)⟩, ⟨139, true, (236983/500000)⟩, ⟨349, false, (125419/200000)⟩, ⟨258, true, (17759/40000)⟩, ⟨234, true, (147503/500000)⟩, ⟨89, true, (219163/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 86, [36, 65, 86], ⟨169, true, (72803/200000)⟩⟩, ⟨.polynomial 50, [36, 66, 32], ⟨189, true, (48569/125000)⟩⟩, ⟨.polynomial 52, [8], ⟨123, true, (147503/500000)⟩⟩, ⟨.polynomial 53, [56], ⟨134, false, (333023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 106, 113, 29, 50, 107, 97], ⟨478, true, (66767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [88, 106, 111, 32, 26, 79], ⟨269, false, (557373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [89, 107, 112, 33, 17, 50, 99], ⟨456, true, (6823/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 108, 113, 34, 46, 112, 50], ⟨146, true, (58941/250000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (58941/250000)⟩, ⟨456, true, (6823/40000)⟩, ⟨269, false, (557373/1000000)⟩, ⟨478, true, (66767/500000)⟩, ⟨134, false, (333023/500000)⟩, ⟨123, true, (147503/500000)⟩, ⟨189, true, (48569/125000)⟩, ⟨169, true, (72803/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 109, 114, 35, 18, 53, 50], ⟨469, true, (42073/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [92, 110, 115, 36, 18, 14], ⟨568, true, (148059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [91, 32, 119, 34, 90, 83], ⟨378, false, (464219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 33, 120, 35, 118, 14, 99], ⟨179, true, (16773/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 108, 118, 41, 38, 69, 7], ⟨467, true, (170541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [9, 5, 60, 112, 47, 105, 101], ⟨569, true, (15773/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 6, 61, 113, 86, 84], ⟨169, false, (542071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [76, 2, 112, 114, 29, 39], ⟨36, true, (8551/62500)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (8551/62500)⟩, ⟨169, false, (542071/1000000)⟩, ⟨569, true, (15773/125000)⟩, ⟨467, true, (170541/1000000)⟩, ⟨179, true, (16773/125000)⟩, ⟨378, false, (464219/1000000)⟩, ⟨568, true, (148059/1000000)⟩, ⟨469, true, (42073/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨36, true, (8551/62500)⟩, ⟨169, false, (542071/1000000)⟩, ⟨569, true, (15773/125000)⟩, ⟨467, true, (170541/1000000)⟩, ⟨179, true, (16773/125000)⟩, ⟨378, false, (464219/1000000)⟩, ⟨568, true, (148059/1000000)⟩, ⟨469, true, (42073/200000)⟩, ⟨146, true, (58941/250000)⟩, ⟨456, true, (6823/40000)⟩, ⟨269, false, (557373/1000000)⟩, ⟨134, false, (333023/500000)⟩, ⟨123, true, (147503/500000)⟩, ⟨189, true, (48569/125000)⟩, ⟨169, true, (72803/200000)⟩, ⟨158, true, (97057/250000)⟩, ⟨149, true, (13793/40000)⟩, ⟨389, true, (179651/500000)⟩, ⟨139, true, (236983/500000)⟩, ⟨349, false, (125419/200000)⟩, ⟨234, true, (147503/500000)⟩, ⟨89, true, (219163/500000)⟩, ⟨69, true, (98197/250000)⟩, ⟨39, true, (7837/15625)⟩, ⟨35, true, (597541/1000000)⟩, ⟨28, true, (369741/1000000)⟩, ⟨25, true, (202251/500000)⟩, ⟨689, true, (86651/500000)⟩, ⟨168, true, (109881/1000000)⟩, ⟨357, true, (42599/200000)⟩, ⟨79, true, (58511/500000)⟩, ⟨37, true, (145773/500000)⟩, ⟨47, true, (136791/1000000)⟩, ⟨26, true, (183741/1000000)⟩, ⟨46, true, (97309/500000)⟩, ⟨589, true, (99007/1000000)⟩, ⟨137, true, (124347/500000)⟩, ⟨15, true, (48497/500000)⟩, ⟨14, true, (74039/500000)⟩, ⟨13, true, (63267/500000)⟩, ⟨148, true, (54941/250000)⟩, ⟨48, true, (197133/1000000)⟩, ⟨239, true, (352319/1000000)⟩, ⟨18, true, (36259/250000)⟩, ⟨145, true, (166977/500000)⟩, ⟨349, true, (191363/500000)⟩, ⟨347, false, (241593/500000)⟩, ⟨237, true, (286039/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 29, 31, 32, 33, 34, 38, 39, 40, 42, 43, 46, 49, 53, 54, 55, 56, 59, 62, 65, 66, 69, 72, 77, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 3, 76, 78, 39, 38, 87], ⟨16, true, (28859/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [47, 4, 77, 79, 21, 48], ⟨236, true, (22367/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [48, 5, 78, 80, 81, 38], ⟨136, true, (75691/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [49, 6, 79, 81, 14, 73], ⟨146, false, (97939/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,9, false⟩, [55, 8, 77, 40, 49, 20], ⟨479, true, (15113/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [56, 9, 78, 41, 22, 18], ⟨789, true, (122243/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 10, 1, 76, 40, 5, 28], ⟨67, true, (194233/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 11, 2, 77, 48, 50, 28], ⟨78, true, (27397/125000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (27397/125000)⟩, ⟨67, true, (194233/1000000)⟩, ⟨789, true, (122243/1000000)⟩, ⟨479, true, (15113/125000)⟩, ⟨146, false, (97939/250000)⟩, ⟨136, true, (75691/500000)⟩, ⟨236, true, (22367/200000)⟩, ⟨16, true, (28859/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [57, 12, 3, 78, 28, 20, 50], ⟨237, true, (153269/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [58, 13, 4, 79, 20, 28], ⟨347, false, (464837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [59, 14, 5, 80, 89, 28], ⟨137, true, (50303/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [60, 15, 6, 81, 60], ⟨479, false, (234997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [61, 16, 7, 82, 20, 26], ⟨167, true, (28339/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [62, 17, 8, 83, 53, 26], ⟨178, true, (141987/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 18, 9, 84, 83, 42, 41], ⟨678, true, (56787/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 80, 19, 2, 59, 24, 86], ⟨457, true, (153541/1000000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (153541/1000000)⟩, ⟨678, true, (56787/500000)⟩, ⟨178, true, (141987/1000000)⟩, ⟨167, true, (28339/200000)⟩, ⟨479, false, (234997/1000000)⟩, ⟨137, true, (50303/200000)⟩, ⟨347, false, (464837/1000000)⟩, ⟨237, true, (153269/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [17, 81, 20, 3, 31, 22, 51], ⟨578, true, (160769/1000000)⟩⟩, ⟨.polynomial 106, [17, 51, 95], ⟨34, true, (212217/500000)⟩⟩, ⟨.polynomial 56, [50, 106, 2], ⟨45, true, (95833/250000)⟩⟩, ⟨.polynomial 57, [107, 11, 2], ⟨58, true, (94589/200000)⟩⟩, ⟨.polynomial 58, [13, 50, 85], ⟨69, true, (80851/200000)⟩⟩, ⟨.polynomial 88, [13, 51, 15], ⟨89, true, (458441/1000000)⟩⟩, ⟨.polynomial 89, [20, 105, 100], ⟨234, true, (59567/200000)⟩⟩, ⟨.polynomial 61, [101, 99, 26], ⟨347, true, (356541/1000000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (356541/1000000)⟩, ⟨234, true, (59567/200000)⟩, ⟨89, true, (458441/1000000)⟩, ⟨69, true, (80851/200000)⟩, ⟨58, true, (94589/200000)⟩, ⟨45, true, (95833/250000)⟩, ⟨34, true, (212217/500000)⟩, ⟨578, true, (160769/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨347, true, (356541/1000000)⟩, ⟨234, true, (59567/200000)⟩, ⟨89, true, (458441/1000000)⟩, ⟨69, true, (80851/200000)⟩, ⟨58, true, (94589/200000)⟩, ⟨45, true, (95833/250000)⟩, ⟨34, true, (212217/500000)⟩, ⟨457, true, (153541/1000000)⟩, ⟨678, true, (56787/500000)⟩, ⟨178, true, (141987/1000000)⟩, ⟨167, true, (28339/200000)⟩, ⟨479, false, (234997/1000000)⟩, ⟨137, true, (50303/200000)⟩, ⟨347, false, (464837/1000000)⟩, ⟨237, true, (153269/500000)⟩, ⟨78, true, (27397/125000)⟩, ⟨67, true, (194233/1000000)⟩, ⟨789, true, (122243/1000000)⟩, ⟨479, true, (15113/125000)⟩, ⟨146, false, (97939/250000)⟩, ⟨136, true, (75691/500000)⟩, ⟨569, true, (15773/125000)⟩, ⟨179, true, (16773/125000)⟩, ⟨378, false, (464219/1000000)⟩, ⟨469, true, (42073/200000)⟩, ⟨146, true, (58941/250000)⟩, ⟨456, true, (6823/40000)⟩, ⟨269, false, (557373/1000000)⟩, ⟨134, false, (333023/500000)⟩, ⟨123, true, (147503/500000)⟩, ⟨389, true, (179651/500000)⟩, ⟨39, true, (7837/15625)⟩, ⟨35, true, (597541/1000000)⟩, ⟨28, true, (369741/1000000)⟩, ⟨25, true, (202251/500000)⟩, ⟨168, true, (109881/1000000)⟩, ⟨357, true, (42599/200000)⟩, ⟨37, true, (145773/500000)⟩, ⟨26, true, (183741/1000000)⟩, ⟨15, true, (48497/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨128, false, (162188228181/200000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 28, 29, 31, 32, 33, 34, 35, 36, 41, 47, 48, 49, 50, 52, 53, 55, 57, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [70, 66, 24], ⟨349, true, (79273/200000)⟩⟩, ⟨.polynomial 90, [37, 13, 61], ⟨135, true, (55751/100000)⟩⟩, ⟨.polynomial 91, [22, 69, 37], ⟨138, true, (354263/1000000)⟩⟩, ⟨.polynomial 63, [15, 68, 25], ⟨139, true, (478699/1000000)⟩⟩, ⟨.polynomial 64, [72, 71, 12], ⟨378, true, (149787/500000)⟩⟩, ⟨.polynomial 66, [12, 67, 65], ⟨145, true, (339541/1000000)⟩⟩, ⟨.polynomial 67, [68, 24, 28], ⟨149, true, (43511/125000)⟩⟩, ⟨.polynomial 68, [17, 29, 64], ⟨169, true, (368879/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (368879/1000000)⟩, ⟨149, true, (43511/125000)⟩, ⟨145, true, (339541/1000000)⟩, ⟨378, true, (149787/500000)⟩, ⟨139, true, (478699/1000000)⟩, ⟨138, true, (354263/1000000)⟩, ⟨135, true, (55751/100000)⟩, ⟨349, true, (79273/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [17, 30, 25], ⟨189, true, (199207/500000)⟩⟩, ⟨.polynomial 3, [90, 11, 42, 87, 62], ⟨18, true, (38199/250000)⟩⟩, ⟨.polynomial 5, [91, 84, 43, 86, 57], ⟨24, true, (277209/1000000)⟩⟩, ⟨.polynomial 107, [17, 79, 48, 81, 24], ⟨36, true, (71623/500000)⟩⟩, ⟨.polynomial 70, [13, 8, 41, 11, 40], ⟨239, true, (389617/1000000)⟩⟩, ⟨.polynomial 92, [14, 81, 27, 83, 26], ⟨236, true, (30229/250000)⟩⟩, ⟨.polynomial 93, [85, 82, 84, 26, 27], ⟨136, true, (78961/500000)⟩⟩, ⟨.polynomial 8, [4, 79, 20, 89, 64], ⟨48, true, (203709/1000000)⟩⟩]
def state37 : List Endpoint := [⟨48, true, (203709/1000000)⟩, ⟨136, true, (78961/500000)⟩, ⟨236, true, (30229/250000)⟩, ⟨239, true, (389617/1000000)⟩, ⟨36, true, (71623/500000)⟩, ⟨24, true, (277209/1000000)⟩, ⟨18, true, (38199/250000)⟩, ⟨189, true, (199207/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [17, 9, 92, 15, 44], ⟨249, true, (475711/1000000)⟩⟩, ⟨.polynomial 94, [93, 43, 92, 11, 36], ⟨245, true, (314777/1000000)⟩⟩, ⟨.polynomial 9, [94, 82, 92, 12, 67], ⟨148, true, (55539/250000)⟩⟩, ⟨.polynomial 10, [83, 12, 82, 0, 61], ⟨489, true, (14343/125000)⟩⟩, ⟨.polynomial 95, [25, 79, 59, 83, 62], ⟨59, true, (96651/1000000)⟩⟩, ⟨.polynomial 72, [102, 17, 99, 50, 67], ⟨13, true, (130533/1000000)⟩⟩, ⟨.polynomial 12, [103, 15, 100, 98, 68], ⟨14, true, (149463/1000000)⟩⟩, ⟨.polynomial 74, [0, 82, 101, 17, 64], ⟨15, true, (98397/1000000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (98397/1000000)⟩, ⟨14, true, (149463/1000000)⟩, ⟨13, true, (130533/1000000)⟩, ⟨59, true, (96651/1000000)⟩, ⟨489, true, (14343/125000)⟩, ⟨148, true, (55539/250000)⟩, ⟨245, true, (314777/1000000)⟩, ⟨249, true, (475711/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [95, 46, 20, 86, 65], ⟨137, true, (252467/1000000)⟩⟩, ⟨.polynomial 76, [50, 47, 87, 17, 66], ⟨167, true, (71337/500000)⟩⟩, ⟨.polynomial 77, [88, 17, 7, 48, 67], ⟨178, true, (72333/500000)⟩⟩, ⟨.polynomial 78, [26, 85, 92, 90, 38], ⟨359, true, (96833/500000)⟩⟩, ⟨.polynomial 96, [91, 19, 8, 87, 69], ⟨589, true, (103257/1000000)⟩⟩, ⟨.polynomial 97, [29, 8, 94, 34, 28, 109, 81], ⟨479, true, (24869/200000)⟩⟩, ⟨.polynomial 79, [25, 9, 60, 110, 95, 34, 82], ⟨789, true, (61813/500000)⟩⟩, ⟨.polynomial 16, [105, 34, 11, 69, 14, 108, 76], ⟨46, true, (51333/250000)⟩⟩]
def state39 : List Endpoint := [⟨46, true, (51333/250000)⟩, ⟨789, true, (61813/500000)⟩, ⟨479, true, (24869/200000)⟩, ⟨589, true, (103257/1000000)⟩, ⟨359, true, (96833/500000)⟩, ⟨178, true, (72333/500000)⟩, ⟨167, true, (71337/500000)⟩, ⟨137, true, (252467/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 98, [14, 17, 58, 61, 107, 30, 60], ⟨256, true, (228031/1000000)⟩⟩, ⟨.polynomial 80, [105, 70, 110, 47, 66, 101, 56], ⟨26, true, (19389/100000)⟩⟩, ⟨.polynomial 21, [11, 99, 96, 65, 113, 33, 77], ⟨47, true, (14117/100000)⟩⟩, ⟨.polynomial 23, [69, 97, 108, 12, 115, 111, 77], ⟨27, true, (27461/125000)⟩⟩, ⟨.polynomial 24, [68, 98, 72, 13, 116, 107, 78], ⟨37, true, (37167/125000)⟩⟩, ⟨.polynomial 26, [117, 30, 95, 14, 16, 99, 79], ⟨79, true, (23913/200000)⟩⟩, ⟨.polynomial 27, [96, 109, 103, 32, 10, 100, 79], ⟨357, true, (215511/1000000)⟩⟩, ⟨.polynomial 108, [96, 33, 97, 64, 60, 101, 80], ⟨567, true, (141153/1000000)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (141153/1000000)⟩, ⟨357, true, (215511/1000000)⟩, ⟨79, true, (23913/200000)⟩, ⟨37, true, (37167/125000)⟩, ⟨27, true, (27461/125000)⟩, ⟨47, true, (14117/100000)⟩, ⟨26, true, (19389/100000)⟩, ⟨256, true, (228031/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨567, true, (141153/1000000)⟩, ⟨357, true, (215511/1000000)⟩, ⟨79, true, (23913/200000)⟩, ⟨37, true, (37167/125000)⟩, ⟨27, true, (27461/125000)⟩, ⟨47, true, (14117/100000)⟩, ⟨26, true, (19389/100000)⟩, ⟨256, true, (228031/1000000)⟩, ⟨46, true, (51333/250000)⟩, ⟨789, true, (61813/500000)⟩, ⟨479, true, (24869/200000)⟩, ⟨589, true, (103257/1000000)⟩, ⟨178, true, (72333/500000)⟩, ⟨167, true, (71337/500000)⟩, ⟨137, true, (252467/1000000)⟩, ⟨15, true, (98397/1000000)⟩, ⟨14, true, (149463/1000000)⟩, ⟨13, true, (130533/1000000)⟩, ⟨489, true, (14343/125000)⟩, ⟨148, true, (55539/250000)⟩, ⟨245, true, (314777/1000000)⟩, ⟨249, true, (475711/1000000)⟩, ⟨48, true, (203709/1000000)⟩, ⟨136, true, (78961/500000)⟩, ⟨236, true, (30229/250000)⟩, ⟨239, true, (389617/1000000)⟩, ⟨36, true, (71623/500000)⟩, ⟨18, true, (38199/250000)⟩, ⟨149, true, (43511/125000)⟩, ⟨139, true, (478699/1000000)⟩, ⟨138, true, (354263/1000000)⟩, ⟨349, true, (79273/200000)⟩, ⟨347, true, (356541/1000000)⟩, ⟨45, true, (95833/250000)⟩, ⟨457, true, (153541/1000000)⟩, ⟨479, false, (234997/1000000)⟩, ⟨347, false, (464837/1000000)⟩, ⟨237, true, (153269/500000)⟩, ⟨78, true, (27397/125000)⟩, ⟨67, true, (194233/1000000)⟩, ⟨179, true, (16773/125000)⟩, ⟨269, false, (557373/1000000)⟩, ⟨134, false, (333023/500000)⟩, ⟨25, true, (202251/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 36, 37, 39, 40, 45, 47, 51, 53, 54, 55, 56, 62, 67, 68, 74, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 109, [17, 61, 29, 82, 80, 1, 53], ⟨157, true, (2933/31250)⟩⟩, ⟨.polynomial 100, [20, 2, 31, 35, 72, 0, 43], ⟨578, true, (83327/500000)⟩⟩, ⟨.polynomial 82, [22, 81, 35, 76, 45, 65, 61], ⟨568, true, (38887/250000)⟩⟩, ⟨.polynomial 31, [81, 82, 19, 77, 86, 66, 62], ⟨168, true, (27519/250000)⟩⟩, ⟨.polynomial 83, [32, 73, 33, 67, 35, 0, 46], ⟨689, true, (3619/20000)⟩⟩, ⟨.polynomial 36, [9, 87, 80], ⟨25, true, (50711/125000)⟩⟩, ⟨.polynomial 37, [12, 85, 80], ⟨28, true, (37989/100000)⟩⟩, ⟨.polynomial 101, [33, 15, 79], ⟨34, true, (220789/500000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (220789/500000)⟩, ⟨28, true, (37989/100000)⟩, ⟨25, true, (50711/125000)⟩, ⟨689, true, (3619/20000)⟩, ⟨168, true, (27519/250000)⟩, ⟨568, true, (38887/250000)⟩, ⟨578, true, (83327/500000)⟩, ⟨157, true, (2933/31250)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 40, [11, 10, 75], ⟨39, true, (509901/1000000)⟩⟩, ⟨.polynomial 41, [14, 91, 43], ⟨45, true, (387711/1000000)⟩⟩, ⟨.polynomial 42, [15, 12, 20], ⟨49, true, (9627/25000)⟩⟩, ⟨.polynomial 102, [93, 49, 9], ⟨58, true, (47883/100000)⟩⟩, ⟨.polynomial 103, [51, 14, 72], ⟨69, true, (203399/500000)⟩⟩, ⟨.polynomial 43, [51, 15, 22], ⟨89, true, (462367/1000000)⟩⟩, ⟨.polynomial 104, [38, 91, 86], ⟨234, true, (76729/250000)⟩⟩, ⟨.polynomial 105, [22, 89, 12], ⟨258, true, (476579/1000000)⟩⟩]
def state42 : List Endpoint := [⟨258, true, (476579/1000000)⟩, ⟨234, true, (76729/250000)⟩, ⟨89, true, (462367/1000000)⟩, ⟨69, true, (203399/500000)⟩, ⟨58, true, (47883/100000)⟩, ⟨49, true, (9627/25000)⟩, ⟨45, true, (387711/1000000)⟩, ⟨39, true, (509901/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 84, [52, 83, 51], ⟨349, false, (303417/500000)⟩⟩, ⟨.polynomial 46, [31, 84, 57], ⟨139, true, (479651/1000000)⟩⟩, ⟨.polynomial 47, [87, 86, 13], ⟨389, true, (7339/20000)⟩⟩, ⟨.polynomial 48, [53, 83, 18], ⟨145, true, (340397/1000000)⟩⟩, ⟨.polynomial 85, [84, 30, 60], ⟨149, true, (351529/1000000)⟩⟩, ⟨.polynomial 49, [20, 19, 33], ⟨158, true, (50647/125000)⟩⟩, ⟨.polynomial 86, [35, 62, 82], ⟨169, true, (184929/500000)⟩⟩, ⟨.polynomial 50, [35, 63, 32], ⟨189, true, (100619/250000)⟩⟩]
def state43 : List Endpoint := [⟨189, true, (100619/250000)⟩, ⟨169, true, (184929/500000)⟩, ⟨158, true, (50647/125000)⟩, ⟨149, true, (351529/1000000)⟩, ⟨145, true, (340397/1000000)⟩, ⟨389, true, (7339/20000)⟩, ⟨139, true, (479651/1000000)⟩, ⟨349, false, (303417/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 87, [1, 65], ⟨129, true, (168343/1000000)⟩⟩, ⟨.polynomial 52, [10], ⟨123, true, (76729/250000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (659603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 102, 109, 31, 49, 103, 93], ⟨478, true, (134453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 102, 107, 34, 18, 48, 94], ⟨456, true, (17823/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 103, 108, 35, 45, 107, 48], ⟨146, true, (119279/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 104, 109, 36, 19, 51, 48], ⟨469, true, (218921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [88, 105, 110, 37, 19, 15], ⟨568, true, (7883/50000)⟩⟩]
def state44 : List Endpoint := [⟨568, true, (7883/50000)⟩, ⟨469, true, (218921/1000000)⟩, ⟨146, true, (119279/500000)⟩, ⟨456, true, (17823/100000)⟩, ⟨478, true, (134453/1000000)⟩, ⟨134, false, (659603/1000000)⟩, ⟨123, true, (76729/250000)⟩, ⟨129, true, (168343/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 33, 114, 35, 86, 80], ⟨378, false, (463669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 34, 115, 36, 113, 15, 95], ⟨179, true, (67399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 103, 113, 60, 39, 66, 6], ⟨467, true, (173033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 5, 58, 107, 82, 80], ⟨169, false, (53817/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [72, 1, 106, 108, 28, 39], ⟨36, true, (73917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [73, 2, 107, 109, 54, 53, 118], ⟨16, true, (29567/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [74, 3, 108, 110, 23, 75], ⟨236, true, (122733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [75, 4, 109, 111, 112, 53], ⟨136, true, (4941/31250)⟩⟩]
def state45 : List Endpoint := [⟨136, true, (4941/31250)⟩, ⟨236, true, (122733/1000000)⟩, ⟨16, true, (29567/250000)⟩, ⟨36, true, (73917/500000)⟩, ⟨169, false, (53817/100000)⟩, ⟨467, true, (173033/1000000)⟩, ⟨179, true, (67399/500000)⟩, ⟨378, false, (463669/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨136, true, (4941/31250)⟩, ⟨236, true, (122733/1000000)⟩, ⟨16, true, (29567/250000)⟩, ⟨36, true, (73917/500000)⟩, ⟨169, false, (53817/100000)⟩, ⟨467, true, (173033/1000000)⟩, ⟨179, true, (67399/500000)⟩, ⟨378, false, (463669/1000000)⟩, ⟨568, true, (7883/50000)⟩, ⟨469, true, (218921/1000000)⟩, ⟨146, true, (119279/500000)⟩, ⟨456, true, (17823/100000)⟩, ⟨134, false, (659603/1000000)⟩, ⟨123, true, (76729/250000)⟩, ⟨129, true, (168343/1000000)⟩, ⟨189, true, (100619/250000)⟩, ⟨169, true, (184929/500000)⟩, ⟨158, true, (50647/125000)⟩, ⟨149, true, (351529/1000000)⟩, ⟨145, true, (340397/1000000)⟩, ⟨389, true, (7339/20000)⟩, ⟨139, true, (479651/1000000)⟩, ⟨349, false, (303417/500000)⟩, ⟨234, true, (76729/250000)⟩, ⟨89, true, (462367/1000000)⟩, ⟨69, true, (203399/500000)⟩, ⟨39, true, (509901/1000000)⟩, ⟨34, true, (220789/500000)⟩, ⟨28, true, (37989/100000)⟩, ⟨25, true, (50711/125000)⟩, ⟨689, true, (3619/20000)⟩, ⟨168, true, (27519/250000)⟩, ⟨157, true, (2933/31250)⟩, ⟨567, true, (141153/1000000)⟩, ⟨357, true, (215511/1000000)⟩, ⟨79, true, (23913/200000)⟩, ⟨47, true, (14117/100000)⟩, ⟨26, true, (19389/100000)⟩, ⟨256, true, (228031/1000000)⟩, ⟨46, true, (51333/250000)⟩, ⟨589, true, (103257/1000000)⟩, ⟨137, true, (252467/1000000)⟩, ⟨15, true, (98397/1000000)⟩, ⟨14, true, (149463/1000000)⟩, ⟨13, true, (130533/1000000)⟩, ⟨148, true, (55539/250000)⟩, ⟨48, true, (203709/1000000)⟩, ⟨239, true, (389617/1000000)⟩, ⟨18, true, (38199/250000)⟩, ⟨349, true, (79273/200000)⟩, ⟨347, false, (464837/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 45, 46, 47, 48, 51, 54, 55, 56, 57, 59, 62, 65, 67, 71, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [50, 5, 77, 79, 12, 71], ⟨146, false, (377063/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,9, false⟩, [55, 7, 75, 42, 50, 19], ⟨479, true, (124813/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [56, 8, 76, 43, 22, 17], ⟨789, true, (125933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 9, 1, 74, 30, 47, 29], ⟨37, true, (297587/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [56, 10, 2, 75, 43, 6, 29], ⟨67, true, (100859/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 11, 3, 76, 51, 53, 29], ⟨78, true, (14371/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [58, 12, 4, 77, 29, 19, 53], ⟨237, true, (323557/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [59, 13, 5, 78, 92, 21], ⟨127, true, (47683/250000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (47683/250000)⟩, ⟨237, true, (323557/1000000)⟩, ⟨78, true, (14371/62500)⟩, ⟨67, true, (100859/500000)⟩, ⟨37, true, (297587/1000000)⟩, ⟨789, true, (125933/1000000)⟩, ⟨479, true, (124813/1000000)⟩, ⟨146, false, (377063/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [60, 14, 6, 79, 20, 30], ⟨347, false, (14269/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [61, 15, 7, 80, 89, 30], ⟨137, true, (253373/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [62, 16, 8, 81, 62], ⟨479, false, (234383/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [63, 17, 9, 82, 21, 27], ⟨167, true, (143999/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [64, 18, 10, 83, 57, 27], ⟨178, true, (145779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 19, 11, 84, 83, 44, 43], ⟨678, true, (28827/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [18, 81, 20, 2, 33, 25, 86], ⟨457, true, (1571/10000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [19, 82, 21, 3, 32, 23, 55], ⟨578, true, (169057/1000000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (169057/1000000)⟩, ⟨457, true, (1571/10000)⟩, ⟨678, true, (28827/250000)⟩, ⟨178, true, (145779/1000000)⟩, ⟨167, true, (143999/1000000)⟩, ⟨479, false, (234383/1000000)⟩, ⟨137, true, (253373/1000000)⟩, ⟨347, false, (14269/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 106, [19, 55, 95], ⟨34, true, (223083/500000)⟩⟩, ⟨.polynomial 110, [13, 106, 51], ⟨35, true, (303049/500000)⟩⟩, ⟨.polynomial 56, [54, 107, 3], ⟨45, true, (39127/100000)⟩⟩, ⟨.polynomial 111, [108, 14, 52], ⟨56, true, (435871/1000000)⟩⟩, ⟨.polynomial 57, [109, 14, 4], ⟨58, true, (491993/1000000)⟩⟩, ⟨.polynomial 58, [16, 56, 88], ⟨69, true, (414283/1000000)⟩⟩, ⟨.polynomial 88, [16, 57, 19], ⟨89, true, (237717/500000)⟩⟩, ⟨.polynomial 89, [24, 107, 102], ⟨234, true, (308733/1000000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (308733/1000000)⟩, ⟨89, true, (237717/500000)⟩, ⟨69, true, (414283/1000000)⟩, ⟨58, true, (491993/1000000)⟩, ⟨56, true, (435871/1000000)⟩, ⟨45, true, (39127/100000)⟩, ⟨35, true, (303049/500000)⟩, ⟨34, true, (223083/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨234, true, (308733/1000000)⟩, ⟨89, true, (237717/500000)⟩, ⟨69, true, (414283/1000000)⟩, ⟨58, true, (491993/1000000)⟩, ⟨56, true, (435871/1000000)⟩, ⟨45, true, (39127/100000)⟩, ⟨35, true, (303049/500000)⟩, ⟨34, true, (223083/500000)⟩, ⟨457, true, (1571/10000)⟩, ⟨678, true, (28827/250000)⟩, ⟨178, true, (145779/1000000)⟩, ⟨167, true, (143999/1000000)⟩, ⟨479, false, (234383/1000000)⟩, ⟨137, true, (253373/1000000)⟩, ⟨347, false, (14269/31250)⟩, ⟨127, true, (47683/250000)⟩, ⟨237, true, (323557/1000000)⟩, ⟨78, true, (14371/62500)⟩, ⟨67, true, (100859/500000)⟩, ⟨37, true, (297587/1000000)⟩, ⟨789, true, (125933/1000000)⟩, ⟨479, true, (124813/1000000)⟩, ⟨146, false, (377063/1000000)⟩, ⟨136, true, (4941/31250)⟩, ⟨467, true, (173033/1000000)⟩, ⟨179, true, (67399/500000)⟩, ⟨378, false, (463669/1000000)⟩, ⟨469, true, (218921/1000000)⟩, ⟨146, true, (119279/500000)⟩, ⟨456, true, (17823/100000)⟩, ⟨134, false, (659603/1000000)⟩, ⟨123, true, (76729/250000)⟩, ⟨389, true, (7339/20000)⟩, ⟨28, true, (37989/100000)⟩, ⟨25, true, (50711/125000)⟩, ⟨168, true, (27519/250000)⟩, ⟨157, true, (2933/31250)⟩, ⟨357, true, (215511/1000000)⟩, ⟨26, true, (19389/100000)⟩, ⟨256, true, (228031/1000000)⟩, ⟨15, true, (98397/1000000)⟩, ⟨14, true, (149463/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 33, 34, 35, 36, 37, 44, 52, 53, 55, 56, 58, 61, 62, 66, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 61, [70, 68, 24], ⟨347, true, (359033/1000000)⟩⟩, ⟨.polynomial 62, [71, 67, 28], ⟨349, true, (404921/1000000)⟩⟩, ⟨.polynomial 90, [39, 15, 38], ⟨135, true, (28137/50000)⟩⟩, ⟨.polynomial 91, [26, 70, 38], ⟨138, true, (90297/250000)⟩⟩, ⟨.polynomial 63, [17, 69, 29], ⟨139, true, (481171/1000000)⟩⟩, ⟨.polynomial 64, [73, 72, 14], ⟨378, true, (75327/250000)⟩⟩, ⟨.polynomial 66, [14, 68, 42], ⟨145, true, (85989/250000)⟩⟩, ⟨.polynomial 67, [69, 28, 32], ⟨149, true, (352611/1000000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (352611/1000000)⟩, ⟨145, true, (85989/250000)⟩, ⟨378, true, (75327/250000)⟩, ⟨139, true, (481171/1000000)⟩, ⟨138, true, (90297/250000)⟩, ⟨135, true, (28137/50000)⟩, ⟨349, true, (404921/1000000)⟩, ⟨347, true, (359033/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [19, 33, 66], ⟨169, true, (371797/1000000)⟩⟩, ⟨.polynomial 69, [19, 34, 29], ⟨189, true, (40651/100000)⟩⟩, ⟨.polynomial 3, [91, 11, 43, 88, 64], ⟨18, true, (39451/250000)⟩⟩, ⟨.polynomial 107, [18, 79, 30, 81, 25], ⟨36, true, (37871/250000)⟩⟩, ⟨.polynomial 70, [12, 7, 43, 10, 42], ⟨239, true, (413627/1000000)⟩⟩, ⟨.polynomial 92, [13, 81, 29, 83, 27], ⟨236, true, (64391/500000)⟩⟩, ⟨.polynomial 93, [85, 82, 84, 27, 28], ⟨136, true, (80573/500000)⟩⟩, ⟨.polynomial 112, [22, 77, 56, 14, 45], ⟨47, true, (144261/1000000)⟩⟩]
def state50 : List Endpoint := [⟨47, true, (144261/1000000)⟩, ⟨136, true, (80573/500000)⟩, ⟨236, true, (64391/500000)⟩, ⟨239, true, (413627/1000000)⟩, ⟨36, true, (37871/250000)⟩, ⟨18, true, (39451/250000)⟩, ⟨189, true, (40651/100000)⟩, ⟨169, true, (371797/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [16, 8, 92, 14, 46], ⟨249, true, (247601/500000)⟩⟩, ⟨.polynomial 94, [93, 46, 92, 10, 39], ⟨245, true, (6781/20000)⟩⟩, ⟨.polynomial 9, [94, 82, 92, 11, 68], ⟨148, true, (112023/500000)⟩⟩, ⟨.polynomial 10, [83, 11, 82, 0, 63], ⟨489, true, (58017/500000)⟩⟩, ⟨.polynomial 95, [25, 80, 60, 83, 64], ⟨59, true, (9853/100000)⟩⟩, ⟨.polynomial 72, [102, 16, 99, 52, 69], ⟨13, true, (831/6250)⟩⟩, ⟨.polynomial 12, [103, 14, 100, 98, 70], ⟨14, true, (75113/500000)⟩⟩, ⟨.polynomial 74, [0, 83, 101, 16, 66], ⟨15, true, (99439/1000000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (99439/1000000)⟩, ⟨14, true, (75113/500000)⟩, ⟨13, true, (831/6250)⟩, ⟨59, true, (9853/100000)⟩, ⟨489, true, (58017/500000)⟩, ⟨148, true, (112023/500000)⟩, ⟨245, true, (6781/20000)⟩, ⟨249, true, (247601/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [95, 49, 19, 86, 67], ⟨137, true, (253679/1000000)⟩⟩, ⟨.polynomial 76, [53, 50, 87, 16, 68], ⟨167, true, (144389/1000000)⟩⟩, ⟨.polynomial 77, [88, 16, 7, 51, 69], ⟨178, true, (73571/500000)⟩⟩, ⟨.polynomial 113, [31, 99, 104, 66, 69], ⟨568, true, (81763/500000)⟩⟩, ⟨.polynomial 114, [61, 92, 31, 102, 77], ⟨48, true, (211229/1000000)⟩⟩, ⟨.polynomial 78, [27, 88, 94, 92, 41], ⟨359, true, (3087/15625)⟩⟩, ⟨.polynomial 96, [93, 20, 10, 90, 73], ⟨589, true, (52573/500000)⟩⟩, ⟨.polynomial 97, [30, 10, 96, 36, 29, 111, 84], ⟨479, true, (15899/125000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (15899/125000)⟩, ⟨589, true, (52573/500000)⟩, ⟨359, true, (3087/15625)⟩, ⟨48, true, (211229/1000000)⟩, ⟨568, true, (81763/500000)⟩, ⟨178, true, (73571/500000)⟩, ⟨167, true, (144389/1000000)⟩, ⟨137, true, (253679/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 79, [26, 11, 64, 112, 97, 35, 85], ⟨789, true, (25473/200000)⟩⟩, ⟨.polynomial 16, [107, 35, 13, 71, 16, 110, 80], ⟨46, true, (106139/500000)⟩⟩, ⟨.polynomial 98, [16, 19, 63, 65, 109, 31, 64], ⟨256, true, (122553/500000)⟩⟩, ⟨.polynomial 80, [107, 54, 112, 51, 68, 103, 61], ⟨26, true, (200781/1000000)⟩⟩, ⟨.polynomial 23, [70, 98, 109, 13, 116, 112, 80], ⟨27, true, (2751/12500)⟩⟩, ⟨.polynomial 24, [43, 99, 74, 14, 117, 108, 81], ⟨37, true, (300227/1000000)⟩⟩, ⟨.polynomial 26, [118, 30, 97, 15, 17, 100, 82], ⟨79, true, (60503/500000)⟩⟩, ⟨.polynomial 27, [98, 110, 104, 32, 9, 101, 82], ⟨357, true, (43437/200000)⟩⟩]
def state53 : List Endpoint := [⟨357, true, (43437/200000)⟩, ⟨79, true, (60503/500000)⟩, ⟨37, true, (300227/1000000)⟩, ⟨27, true, (2751/12500)⟩, ⟨26, true, (200781/1000000)⟩, ⟨256, true, (122553/500000)⟩, ⟨46, true, (106139/500000)⟩, ⟨789, true, (25473/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨357, true, (43437/200000)⟩, ⟨79, true, (60503/500000)⟩, ⟨37, true, (300227/1000000)⟩, ⟨27, true, (2751/12500)⟩, ⟨26, true, (200781/1000000)⟩, ⟨256, true, (122553/500000)⟩, ⟨46, true, (106139/500000)⟩, ⟨789, true, (25473/200000)⟩, ⟨479, true, (15899/125000)⟩, ⟨589, true, (52573/500000)⟩, ⟨48, true, (211229/1000000)⟩, ⟨568, true, (81763/500000)⟩, ⟨178, true, (73571/500000)⟩, ⟨167, true, (144389/1000000)⟩, ⟨137, true, (253679/1000000)⟩, ⟨15, true, (99439/1000000)⟩, ⟨14, true, (75113/500000)⟩, ⟨13, true, (831/6250)⟩, ⟨489, true, (58017/500000)⟩, ⟨148, true, (112023/500000)⟩, ⟨245, true, (6781/20000)⟩, ⟨249, true, (247601/500000)⟩, ⟨47, true, (144261/1000000)⟩, ⟨136, true, (80573/500000)⟩, ⟨236, true, (64391/500000)⟩, ⟨239, true, (413627/1000000)⟩, ⟨36, true, (37871/250000)⟩, ⟨18, true, (39451/250000)⟩, ⟨169, true, (371797/1000000)⟩, ⟨149, true, (352611/1000000)⟩, ⟨139, true, (481171/1000000)⟩, ⟨138, true, (90297/250000)⟩, ⟨349, true, (404921/1000000)⟩, ⟨347, true, (359033/1000000)⟩, ⟨234, true, (308733/1000000)⟩, ⟨457, true, (1571/10000)⟩, ⟨479, false, (234383/1000000)⟩, ⟨347, false, (14269/31250)⟩, ⟨127, true, (47683/250000)⟩, ⟨237, true, (323557/1000000)⟩, ⟨78, true, (14371/62500)⟩, ⟨67, true, (100859/500000)⟩, ⟨179, true, (67399/500000)⟩, ⟨469, true, (218921/1000000)⟩, ⟨134, false, (659603/1000000)⟩, ⟨123, true, (76729/250000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨24, false, (659233271923/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 36, 38, 39, 40, 48, 52, 54, 55, 56, 57, 58, 65, 67, 70, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 109, [17, 63, 30, 84, 82, 0, 55], ⟨157, true, (23651/250000)⟩⟩, ⟨.polynomial 100, [20, 1, 32, 36, 74, 0, 45], ⟨578, true, (86567/500000)⟩⟩, ⟨.polynomial 31, [82, 83, 18, 78, 87, 67, 63], ⟨168, true, (13773/125000)⟩⟩, ⟨.polynomial 83, [32, 74, 33, 68, 35, 0, 47], ⟨689, true, (92599/500000)⟩⟩, ⟨.polynomial 34, [38, 32, 84, 74, 49, 47, 48], ⟨269, true, (87929/250000)⟩⟩, ⟨.polynomial 36, [8, 89, 82], ⟨25, true, (1269/3125)⟩⟩, ⟨.polynomial 37, [10, 87, 82], ⟨28, true, (386781/1000000)⟩⟩, ⟨.polynomial 101, [33, 13, 81], ⟨34, true, (228381/500000)⟩⟩]
def state54 : List Endpoint := [⟨34, true, (228381/500000)⟩, ⟨28, true, (386781/1000000)⟩, ⟨25, true, (1269/3125)⟩, ⟨269, true, (87929/250000)⟩, ⟨689, true, (92599/500000)⟩, ⟨168, true, (13773/125000)⟩, ⟨578, true, (86567/500000)⟩, ⟨157, true, (23651/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [10, 9, 77], ⟨39, true, (514233/1000000)⟩⟩, ⟨.polynomial 41, [31, 93, 44], ⟨45, true, (394361/1000000)⟩⟩, ⟨.polynomial 42, [32, 11, 18], ⟨49, true, (392459/1000000)⟩⟩, ⟨.polynomial 102, [95, 51, 9], ⟨58, true, (49607/100000)⟩⟩, ⟨.polynomial 103, [53, 13, 74], ⟨69, true, (103931/250000)⟩⟩, ⟨.polynomial 43, [53, 14, 20], ⟨89, true, (478307/1000000)⟩⟩, ⟨.polynomial 104, [38, 93, 88], ⟨234, true, (157391/500000)⟩⟩, ⟨.polynomial 105, [20, 91, 26], ⟨258, true, (7838/15625)⟩⟩]
def state55 : List Endpoint := [⟨258, true, (7838/15625)⟩, ⟨234, true, (157391/500000)⟩, ⟨89, true, (478307/1000000)⟩, ⟨69, true, (103931/250000)⟩, ⟨58, true, (49607/100000)⟩, ⟨49, true, (392459/1000000)⟩, ⟨45, true, (394361/1000000)⟩, ⟨39, true, (514233/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 84, [53, 85, 52], ⟨349, false, (597991/1000000)⟩⟩, ⟨.polynomial 46, [31, 86, 59], ⟨139, true, (481477/1000000)⟩⟩, ⟨.polynomial 47, [89, 88, 14], ⟨389, true, (185599/500000)⟩⟩, ⟨.polynomial 48, [54, 85, 18], ⟨145, true, (5386/15625)⟩⟩, ⟨.polynomial 49, [19, 18, 32], ⟨158, true, (2593/6250)⟩⟩, ⟨.polynomial 86, [34, 63, 83], ⟨169, true, (372187/1000000)⟩⟩, ⟨.polynomial 50, [34, 64, 29], ⟨189, true, (81861/200000)⟩⟩, ⟨.polynomial 52, [8], ⟨123, true, (157391/500000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (157391/500000)⟩, ⟨189, true, (81861/200000)⟩, ⟨169, true, (372187/1000000)⟩, ⟨158, true, (2593/6250)⟩, ⟨145, true, (5386/15625)⟩, ⟨389, true, (185599/500000)⟩, ⟨139, true, (481477/1000000)⟩, ⟨349, false, (597991/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 53, [4], ⟨134, false, (10239/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 102, 109, 28, 35, 103, 93], ⟨478, true, (135503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 102, 107, 30, 16, 46, 94], ⟨456, true, (183333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 103, 108, 31, 43, 107, 46], ⟨146, true, (48097/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 104, 109, 32, 17, 49, 46], ⟨469, true, (224219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [88, 105, 110, 33, 17, 13], ⟨568, true, (1029/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 30, 114, 32, 86, 80], ⟨378, false, (231697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 31, 115, 33, 113, 13, 95], ⟨179, true, (33749/250000)⟩⟩]
def state57 : List Endpoint := [⟨179, true, (33749/250000)⟩, ⟨378, false, (231697/500000)⟩, ⟨568, true, (1029/6250)⟩, ⟨469, true, (224219/1000000)⟩, ⟨146, true, (48097/200000)⟩, ⟨456, true, (183333/1000000)⟩, ⟨478, true, (135503/1000000)⟩, ⟨134, false, (10239/15625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨179, true, (33749/250000)⟩, ⟨378, false, (231697/500000)⟩, ⟨568, true, (1029/6250)⟩, ⟨469, true, (224219/1000000)⟩, ⟨146, true, (48097/200000)⟩, ⟨456, true, (183333/1000000)⟩, ⟨478, true, (135503/1000000)⟩, ⟨134, false, (10239/15625)⟩, ⟨123, true, (157391/500000)⟩, ⟨189, true, (81861/200000)⟩, ⟨169, true, (372187/1000000)⟩, ⟨158, true, (2593/6250)⟩, ⟨145, true, (5386/15625)⟩, ⟨389, true, (185599/500000)⟩, ⟨139, true, (481477/1000000)⟩, ⟨349, false, (597991/1000000)⟩, ⟨234, true, (157391/500000)⟩, ⟨89, true, (478307/1000000)⟩, ⟨69, true, (103931/250000)⟩, ⟨39, true, (514233/1000000)⟩, ⟨34, true, (228381/500000)⟩, ⟨28, true, (386781/1000000)⟩, ⟨25, true, (1269/3125)⟩, ⟨269, true, (87929/250000)⟩, ⟨689, true, (92599/500000)⟩, ⟨168, true, (13773/125000)⟩, ⟨157, true, (23651/250000)⟩, ⟨79, true, (60503/500000)⟩, ⟨37, true, (300227/1000000)⟩, ⟨26, true, (200781/1000000)⟩, ⟨46, true, (106139/500000)⟩, ⟨479, true, (15899/125000)⟩, ⟨589, true, (52573/500000)⟩, ⟨48, true, (211229/1000000)⟩, ⟨137, true, (253679/1000000)⟩, ⟨15, true, (99439/1000000)⟩, ⟨14, true, (75113/500000)⟩, ⟨13, true, (831/6250)⟩, ⟨47, true, (144261/1000000)⟩, ⟨136, true, (80573/500000)⟩, ⟨239, true, (413627/1000000)⟩, ⟨36, true, (37871/250000)⟩, ⟨18, true, (39451/250000)⟩, ⟨347, true, (359033/1000000)⟩, ⟨347, false, (14269/31250)⟩, ⟨127, true, (47683/250000)⟩, ⟨237, true, (323557/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 38, 40, 41, 42, 46, 47, 48, 49, 54, 55, 57, 58, 59, 65, 69, 70, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [57, 71, 81, 41, 38, 43, 6], ⟨467, true, (17467/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 5, 40, 75, 51, 49], ⟨169, false, (134013/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [46, 1, 74, 76, 22, 30], ⟨36, true, (7709/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [47, 2, 75, 77, 40, 39, 86], ⟨16, true, (119941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [48, 3, 76, 78, 20, 50], ⟨236, true, (65007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [49, 4, 77, 79, 13, 85, 50], ⟨126, true, (308879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [50, 5, 78, 80, 81, 40], ⟨136, true, (20151/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [51, 6, 79, 81, 14, 73], ⟨146, false, (369419/1000000)⟩⟩]
def state58 : List Endpoint := [⟨146, false, (369419/1000000)⟩, ⟨136, true, (20151/125000)⟩, ⟨126, true, (308879/1000000)⟩, ⟨236, true, (65007/500000)⟩, ⟨16, true, (119941/1000000)⟩, ⟨36, true, (7709/50000)⟩, ⟨169, false, (134013/250000)⟩, ⟨467, true, (17467/100000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 8,9, false⟩, [58, 8, 77, 42, 21, 17], ⟨789, true, (12779/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 9, 40, 75, 29, 46, 28], ⟨37, true, (304257/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [58, 10, 41, 76, 40, 6, 28], ⟨67, true, (51607/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 11, 42, 77, 44, 53, 28], ⟨78, true, (2379/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 12, 43, 78, 28, 20, 52], ⟨237, true, (334671/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [61, 13, 44, 79, 20, 28], ⟨347, false, (113091/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [62, 14, 45, 80, 89, 28], ⟨137, true, (253971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [63, 15, 46, 81, 63], ⟨479, false, (46837/200000)⟩⟩]
def state59 : List Endpoint := [⟨479, false, (46837/200000)⟩, ⟨137, true, (253971/1000000)⟩, ⟨347, false, (113091/250000)⟩, ⟨237, true, (334671/1000000)⟩, ⟨78, true, (2379/10000)⟩, ⟨67, true, (51607/250000)⟩, ⟨37, true, (304257/1000000)⟩, ⟨789, true, (12779/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [64, 16, 47, 82, 20, 26], ⟨167, true, (145133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 17, 48, 83, 82, 42, 41], ⟨678, true, (116281/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 80, 18, 1, 30, 23, 85], ⟨457, true, (159417/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [17, 81, 19, 2, 30, 21, 51], ⟨578, true, (21733/125000)⟩⟩, ⟨.polynomial 106, [17, 50, 94], ⟨34, true, (229729/500000)⟩⟩, ⟨.polynomial 56, [59, 105, 2], ⟨45, true, (198339/500000)⟩⟩, ⟨.polynomial 57, [106, 10, 2], ⟨58, true, (126191/250000)⟩⟩, ⟨.polynomial 58, [12, 50, 85], ⟨69, true, (210217/500000)⟩⟩]
def state60 : List Endpoint := [⟨69, true, (210217/500000)⟩, ⟨58, true, (126191/250000)⟩, ⟨45, true, (198339/500000)⟩, ⟨34, true, (229729/500000)⟩, ⟨578, true, (21733/125000)⟩, ⟨457, true, (159417/1000000)⟩, ⟨678, true, (116281/1000000)⟩, ⟨167, true, (145133/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨69, true, (210217/500000)⟩, ⟨58, true, (126191/250000)⟩, ⟨45, true, (198339/500000)⟩, ⟨34, true, (229729/500000)⟩, ⟨457, true, (159417/1000000)⟩, ⟨678, true, (116281/1000000)⟩, ⟨167, true, (145133/1000000)⟩, ⟨479, false, (46837/200000)⟩, ⟨137, true, (253971/1000000)⟩, ⟨347, false, (113091/250000)⟩, ⟨237, true, (334671/1000000)⟩, ⟨78, true, (2379/10000)⟩, ⟨67, true, (51607/250000)⟩, ⟨37, true, (304257/1000000)⟩, ⟨789, true, (12779/100000)⟩, ⟨146, false, (369419/1000000)⟩, ⟨136, true, (20151/125000)⟩, ⟨126, true, (308879/1000000)⟩, ⟨236, true, (65007/500000)⟩, ⟨467, true, (17467/100000)⟩, ⟨179, true, (33749/250000)⟩, ⟨378, false, (231697/500000)⟩, ⟨469, true, (224219/1000000)⟩, ⟨146, true, (48097/200000)⟩, ⟨456, true, (183333/1000000)⟩, ⟨134, false, (10239/15625)⟩, ⟨123, true, (157391/500000)⟩, ⟨389, true, (185599/500000)⟩, ⟨28, true, (386781/1000000)⟩, ⟨25, true, (1269/3125)⟩, ⟨269, true, (87929/250000)⟩, ⟨168, true, (13773/125000)⟩, ⟨157, true, (23651/250000)⟩, ⟨79, true, (60503/500000)⟩, ⟨26, true, (200781/1000000)⟩, ⟨479, true, (15899/125000)⟩, ⟨15, true, (99439/1000000)⟩, ⟨14, true, (75113/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 27, 28, 29, 31, 32, 37, 45, 46, 47, 49, 50, 51, 53, 55, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 88, [11, 33, 14], ⟨89, true, (60837/125000)⟩⟩, ⟨.polynomial 89, [19, 71, 66], ⟨234, true, (158007/500000)⟩⟩, ⟨.polynomial 60, [19, 69, 33], ⟨128, true, (512063/1000000)⟩⟩, ⟨.polynomial 61, [68, 66, 22], ⟨347, true, (36067/100000)⟩⟩, ⟨.polynomial 62, [69, 65, 26], ⟨349, true, (410219/1000000)⟩⟩, ⟨.polynomial 91, [21, 67, 36], ⟨138, true, (45549/125000)⟩⟩, ⟨.polynomial 63, [14, 66, 26], ⟨139, true, (481967/1000000)⟩⟩, ⟨.polynomial 64, [70, 69, 12], ⟨378, true, (302281/1000000)⟩⟩]
def state61 : List Endpoint := [⟨378, true, (302281/1000000)⟩, ⟨139, true, (481967/1000000)⟩, ⟨138, true, (45549/125000)⟩, ⟨349, true, (410219/1000000)⟩, ⟨347, true, (36067/100000)⟩, ⟨128, true, (512063/1000000)⟩, ⟨234, true, (158007/500000)⟩, ⟨89, true, (60837/125000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [12, 65, 40], ⟨145, true, (347021/1000000)⟩⟩, ⟨.polynomial 67, [66, 44, 29], ⟨149, true, (88797/250000)⟩⟩, ⟨.polynomial 68, [16, 30, 63], ⟨169, true, (373129/1000000)⟩⟩, ⟨.polynomial 3, [86, 10, 39, 84, 61], ⟨18, true, (161153/1000000)⟩⟩, ⟨.polynomial 107, [15, 75, 25, 77, 21], ⟨36, true, (157009/1000000)⟩⟩, ⟨.polynomial 70, [11, 6, 39, 8, 38], ⟨239, true, (214741/500000)⟩⟩, ⟨.polynomial 92, [12, 77, 24, 79, 23], ⟨236, true, (33443/250000)⟩⟩, ⟨.polynomial 93, [81, 78, 80, 23, 24], ⟨136, true, (162781/1000000)⟩⟩]
def state62 : List Endpoint := [⟨136, true, (162781/1000000)⟩, ⟨236, true, (33443/250000)⟩, ⟨239, true, (214741/500000)⟩, ⟨36, true, (157009/1000000)⟩, ⟨18, true, (161153/1000000)⟩, ⟨169, true, (373129/1000000)⟩, ⟨149, true, (88797/250000)⟩, ⟨145, true, (347021/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 112, [19, 73, 53, 12, 41], ⟨47, true, (147889/1000000)⟩⟩, ⟨.polynomial 71, [15, 7, 88, 12, 42], ⟨249, true, (101593/200000)⟩⟩, ⟨.polynomial 94, [89, 42, 88, 9, 33], ⟨245, true, (177133/500000)⟩⟩, ⟨.polynomial 9, [90, 78, 88, 10, 65], ⟨148, true, (225359/1000000)⟩⟩, ⟨.polynomial 10, [79, 10, 78, 0, 60], ⟨489, true, (116817/1000000)⟩⟩, ⟨.polynomial 95, [23, 76, 57, 79, 61], ⟨59, true, (24957/250000)⟩⟩, ⟨.polynomial 72, [97, 15, 95, 48, 66], ⟨13, true, (134421/1000000)⟩⟩, ⟨.polynomial 12, [98, 13, 96, 94, 67], ⟨14, true, (150661/1000000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (150661/1000000)⟩, ⟨13, true, (134421/1000000)⟩, ⟨59, true, (24957/250000)⟩, ⟨489, true, (116817/1000000)⟩, ⟨148, true, (225359/1000000)⟩, ⟨245, true, (177133/500000)⟩, ⟨249, true, (101593/200000)⟩, ⟨47, true, (147889/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 74, [0, 79, 97, 15, 63], ⟨15, true, (100143/1000000)⟩⟩, ⟨.polynomial 75, [91, 45, 18, 82, 64], ⟨137, true, (25407/100000)⟩⟩, ⟨.polynomial 76, [49, 46, 83, 15, 65], ⟨167, true, (72661/500000)⟩⟩, ⟨.polynomial 115, [99, 57, 27, 94, 65], ⟨689, true, (190189/1000000)⟩⟩, ⟨.polynomial 114, [56, 87, 29, 97, 73], ⟨48, true, (108187/500000)⟩⟩, ⟨.polynomial 116, [17, 96, 101, 26, 80], ⟨168, true, (111093/1000000)⟩⟩, ⟨.polynomial 78, [25, 84, 90, 88, 37], ⟨359, true, (199839/1000000)⟩⟩, ⟨.polynomial 117, [57, 105, 5, 60, 41, 6, 80], ⟨127, true, (48229/250000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (48229/250000)⟩, ⟨359, true, (199839/1000000)⟩, ⟨168, true, (111093/1000000)⟩, ⟨48, true, (108187/500000)⟩, ⟨689, true, (190189/1000000)⟩, ⟨167, true, (72661/500000)⟩, ⟨137, true, (25407/100000)⟩, ⟨15, true, (100143/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 97, [28, 10, 92, 34, 27, 106, 81], ⟨479, true, (129081/1000000)⟩⟩, ⟨.polynomial 79, [25, 11, 60, 107, 93, 34, 82], ⟨789, true, (32443/250000)⟩⟩, ⟨.polynomial 16, [103, 34, 13, 68, 16, 106, 77], ⟨46, true, (27091/125000)⟩⟩, ⟨.polynomial 80, [102, 48, 107, 45, 63, 98, 56], ⟨26, true, (51463/250000)⟩⟩, ⟨.polynomial 23, [65, 93, 104, 12, 110, 107, 76], ⟨27, true, (220247/1000000)⟩⟩, ⟨.polynomial 26, [111, 27, 91, 13, 15, 94, 77], ⟨79, true, (60937/500000)⟩⟩, ⟨.polynomial 27, [92, 104, 98, 29, 7, 95, 77], ⟨357, true, (109129/500000)⟩⟩, ⟨.polynomial 109, [16, 93, 32, 113, 112, 0, 86], ⟨157, true, (94983/1000000)⟩⟩]
def state65 : List Endpoint := [⟨157, true, (94983/1000000)⟩, ⟨357, true, (109129/500000)⟩, ⟨79, true, (60937/500000)⟩, ⟨27, true, (220247/1000000)⟩, ⟨26, true, (51463/250000)⟩, ⟨46, true, (27091/125000)⟩, ⟨789, true, (32443/250000)⟩, ⟨479, true, (129081/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨157, true, (94983/1000000)⟩, ⟨357, true, (109129/500000)⟩, ⟨79, true, (60937/500000)⟩, ⟨27, true, (220247/1000000)⟩, ⟨26, true, (51463/250000)⟩, ⟨46, true, (27091/125000)⟩, ⟨789, true, (32443/250000)⟩, ⟨479, true, (129081/1000000)⟩, ⟨127, true, (48229/250000)⟩, ⟨168, true, (111093/1000000)⟩, ⟨48, true, (108187/500000)⟩, ⟨689, true, (190189/1000000)⟩, ⟨167, true, (72661/500000)⟩, ⟨137, true, (25407/100000)⟩, ⟨15, true, (100143/1000000)⟩, ⟨14, true, (150661/1000000)⟩, ⟨13, true, (134421/1000000)⟩, ⟨489, true, (116817/1000000)⟩, ⟨148, true, (225359/1000000)⟩, ⟨245, true, (177133/500000)⟩, ⟨249, true, (101593/200000)⟩, ⟨47, true, (147889/1000000)⟩, ⟨136, true, (162781/1000000)⟩, ⟨236, true, (33443/250000)⟩, ⟨239, true, (214741/500000)⟩, ⟨36, true, (157009/1000000)⟩, ⟨18, true, (161153/1000000)⟩, ⟨169, true, (373129/1000000)⟩, ⟨138, true, (45549/125000)⟩, ⟨347, true, (36067/100000)⟩, ⟨234, true, (158007/500000)⟩, ⟨457, true, (159417/1000000)⟩, ⟨479, false, (46837/200000)⟩, ⟨347, false, (113091/250000)⟩, ⟨237, true, (334671/1000000)⟩, ⟨78, true, (2379/10000)⟩, ⟨67, true, (51607/250000)⟩, ⟨37, true, (304257/1000000)⟩, ⟨126, true, (308879/1000000)⟩, ⟨179, true, (33749/250000)⟩, ⟨469, true, (224219/1000000)⟩, ⟨134, false, (10239/15625)⟩, ⟨123, true, (157391/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 36, 38, 44, 47, 49, 50, 51, 52, 53, 57, 60, 62, 65, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 100, [18, 1, 28, 31, 69, 0, 41], ⟨578, true, (177187/1000000)⟩⟩, ⟨.polynomial 34, [31, 28, 77, 67, 43, 41, 42], ⟨269, true, (181987/500000)⟩⟩, ⟨.polynomial 36, [5, 81, 75], ⟨25, true, (406247/1000000)⟩⟩, ⟨.polynomial 37, [7, 80, 75], ⟨28, true, (97963/250000)⟩⟩, ⟨.polynomial 101, [29, 9, 74], ⟨34, true, (466737/1000000)⟩⟩, ⟨.polynomial 40, [42, 7, 70], ⟨39, true, (519131/1000000)⟩⟩, ⟨.polynomial 41, [27, 85, 37], ⟨45, true, (200153/500000)⟩⟩, ⟨.polynomial 42, [28, 9, 14], ⟨49, true, (99711/250000)⟩⟩]
def state66 : List Endpoint := [⟨49, true, (99711/250000)⟩, ⟨45, true, (200153/500000)⟩, ⟨39, true, (519131/1000000)⟩, ⟨34, true, (466737/1000000)⟩, ⟨28, true, (97963/250000)⟩, ⟨25, true, (406247/1000000)⟩, ⟨269, true, (181987/500000)⟩, ⟨578, true, (177187/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 103, [44, 10, 66], ⟨69, true, (210651/500000)⟩⟩, ⟨.polynomial 43, [44, 11, 15], ⟨89, true, (244773/500000)⟩⟩, ⟨.polynomial 104, [33, 85, 80], ⟨234, true, (79943/250000)⟩⟩, ⟨.polynomial 118, [49, 83, 20], ⟨128, true, (128243/250000)⟩⟩, ⟨.polynomial 84, [45, 77, 44], ⟨349, false, (593549/1000000)⟩⟩, ⟨.polynomial 46, [26, 78, 52], ⟨139, true, (241033/500000)⟩⟩, ⟨.polynomial 48, [45, 76, 14], ⟨145, true, (1737/5000)⟩⟩, ⟨.polynomial 86, [27, 54, 73], ⟨169, true, (186659/500000)⟩⟩]
def state67 : List Endpoint := [⟨169, true, (186659/500000)⟩, ⟨145, true, (1737/5000)⟩, ⟨139, true, (241033/500000)⟩, ⟨349, false, (593549/1000000)⟩, ⟨128, true, (128243/250000)⟩, ⟨234, true, (79943/250000)⟩, ⟨89, true, (244773/500000)⟩, ⟨69, true, (210651/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 52, [5], ⟨123, true, (79943/250000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (3263/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 91, 97, 21, 28, 92, 82], ⟨478, true, (68111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 91, 96, 23, 12, 38, 83], ⟨456, true, (7473/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 92, 97, 24, 35, 96, 38], ⟨146, true, (120917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [77, 93, 98, 25, 13, 41, 38], ⟨469, true, (227903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [78, 94, 99, 26, 48, 10], ⟨168, true, (111243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [77, 24, 102, 60, 76, 70], ⟨378, false, (463011/1000000)⟩⟩]
def state68 : List Endpoint := [⟨378, false, (463011/1000000)⟩, ⟨168, true, (111243/1000000)⟩, ⟨469, true, (227903/1000000)⟩, ⟨146, true, (120917/500000)⟩, ⟨456, true, (7473/40000)⟩, ⟨478, true, (68111/500000)⟩, ⟨134, false, (3263/5000)⟩, ⟨123, true, (79943/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 25, 103, 61, 102, 10, 84], ⟨179, true, (135059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 92, 102, 50, 46, 54, 6], ⟨467, true, (88017/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [74, 37, 24, 98, 106, 52, 104], ⟨16, true, (121597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 6, 49, 97, 73, 71], ⟨169, false, (106969/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [61, 2, 96, 98, 23, 65], ⟨36, true, (79253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [62, 3, 97, 99, 18, 63], ⟨236, true, (8409/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [63, 4, 98, 100, 13, 106, 38], ⟨126, true, (78297/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [64, 5, 99, 101, 102, 44], ⟨136, true, (162801/1000000)⟩⟩]
def state69 : List Endpoint := [⟨136, true, (162801/1000000)⟩, ⟨126, true, (78297/250000)⟩, ⟨236, true, (8409/62500)⟩, ⟨36, true, (79253/500000)⟩, ⟨169, false, (106969/200000)⟩, ⟨16, true, (121597/1000000)⟩, ⟨467, true, (88017/500000)⟩, ⟨179, true, (135059/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨136, true, (162801/1000000)⟩, ⟨126, true, (78297/250000)⟩, ⟨236, true, (8409/62500)⟩, ⟨36, true, (79253/500000)⟩, ⟨169, false, (106969/200000)⟩, ⟨16, true, (121597/1000000)⟩, ⟨467, true, (88017/500000)⟩, ⟨179, true, (135059/1000000)⟩, ⟨378, false, (463011/1000000)⟩, ⟨168, true, (111243/1000000)⟩, ⟨469, true, (227903/1000000)⟩, ⟨146, true, (120917/500000)⟩, ⟨456, true, (7473/40000)⟩, ⟨134, false, (3263/5000)⟩, ⟨123, true, (79943/250000)⟩, ⟨169, true, (186659/500000)⟩, ⟨145, true, (1737/5000)⟩, ⟨139, true, (241033/500000)⟩, ⟨349, false, (593549/1000000)⟩, ⟨234, true, (79943/250000)⟩, ⟨89, true, (244773/500000)⟩, ⟨69, true, (210651/500000)⟩, ⟨39, true, (519131/1000000)⟩, ⟨34, true, (466737/1000000)⟩, ⟨28, true, (97963/250000)⟩, ⟨25, true, (406247/1000000)⟩, ⟨269, true, (181987/500000)⟩, ⟨578, true, (177187/1000000)⟩, ⟨157, true, (94983/1000000)⟩, ⟨79, true, (60937/500000)⟩, ⟨26, true, (51463/250000)⟩, ⟨46, true, (27091/125000)⟩, ⟨789, true, (32443/250000)⟩, ⟨479, true, (129081/1000000)⟩, ⟨48, true, (108187/500000)⟩, ⟨15, true, (100143/1000000)⟩, ⟨14, true, (150661/1000000)⟩, ⟨13, true, (134421/1000000)⟩, ⟨47, true, (147889/1000000)⟩, ⟨239, true, (214741/500000)⟩, ⟨18, true, (161153/1000000)⟩, ⟨347, false, (113091/250000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 42, 46, 47, 48, 53, 56, 58, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [41, 6, 67, 69, 13, 61], ⟨146, false, (365149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [44, 8, 34, 62, 24, 38, 23], ⟨37, true, (154471/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [45, 9, 35, 63, 33, 7, 23], ⟨67, true, (104851/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [46, 10, 36, 64, 37, 43, 23], ⟨78, true, (30421/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [47, 11, 37, 65, 23, 18, 43], ⟨237, true, (341847/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [48, 12, 38, 66, 18, 23], ⟨347, false, (90003/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [49, 13, 39, 67, 76, 23], ⟨137, true, (254163/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [50, 14, 40, 68, 50], ⟨479, false, (117061/500000)⟩⟩]
def state70 : List Endpoint := [⟨479, false, (117061/500000)⟩, ⟨137, true, (254163/1000000)⟩, ⟨347, false, (90003/200000)⟩, ⟨237, true, (341847/1000000)⟩, ⟨78, true, (30421/125000)⟩, ⟨67, true, (104851/500000)⟩, ⟨37, true, (154471/500000)⟩, ⟨146, false, (365149/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [51, 15, 41, 69, 19, 23], ⟨167, true, (145787/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 66, 16, 0, 25, 21, 71], ⟨457, true, (5029/31250)⟩⟩, ⟨.polynomial 106, [13, 41, 79], ⟨34, true, (234117/500000)⟩⟩, ⟨.polynomial 56, [49, 89, 1], ⟨45, true, (401817/1000000)⟩⟩, ⟨.polynomial 57, [90, 8, 39], ⟨58, true, (102711/200000)⟩⟩, ⟨.polynomial 58, [10, 42, 70], ⟨69, true, (6634/15625)⟩⟩, ⟨.polynomial 88, [10, 43, 46], ⟨89, true, (247507/500000)⟩⟩, ⟨.polynomial 89, [17, 89, 84], ⟨234, true, (10017/31250)⟩⟩]
def state71 : List Endpoint := [⟨234, true, (10017/31250)⟩, ⟨89, true, (247507/500000)⟩, ⟨69, true, (6634/15625)⟩, ⟨58, true, (102711/200000)⟩, ⟨45, true, (401817/1000000)⟩, ⟨34, true, (234117/500000)⟩, ⟨457, true, (5029/31250)⟩, ⟨167, true, (145787/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 60, [17, 87, 25], ⟨128, true, (517431/1000000)⟩⟩, ⟨.polynomial 61, [86, 84, 23], ⟨347, true, (181017/500000)⟩⟩, ⟨.polynomial 62, [87, 83, 28], ⟨349, true, (413903/1000000)⟩⟩, ⟨.polynomial 91, [19, 85, 28], ⟨138, true, (91761/250000)⟩⟩, ⟨.polynomial 63, [13, 84, 27], ⟨139, true, (241111/500000)⟩⟩, ⟨.polynomial 66, [11, 82, 49], ⟨145, true, (348911/1000000)⟩⟩, ⟨.polynomial 67, [83, 55, 29], ⟨149, true, (17857/50000)⟩⟩, ⟨.polynomial 68, [14, 30, 80], ⟨169, true, (186923/500000)⟩⟩]
def state72 : List Endpoint := [⟨169, true, (186923/500000)⟩, ⟨149, true, (17857/50000)⟩, ⟨145, true, (348911/1000000)⟩, ⟨139, true, (241111/500000)⟩, ⟨138, true, (91761/250000)⟩, ⟨349, true, (413903/1000000)⟩, ⟨347, true, (181017/500000)⟩, ⟨128, true, (517431/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 3, [103, 9, 48, 101, 78], ⟨18, true, (163623/1000000)⟩⟩, ⟨.polynomial 107, [14, 92, 23, 94, 19], ⟨36, true, (160611/1000000)⟩⟩, ⟨.polynomial 70, [10, 5, 40, 7, 39], ⟨239, true, (109917/250000)⟩⟩, ⟨.polynomial 92, [11, 94, 22, 96, 21], ⟨236, true, (136889/1000000)⟩⟩, ⟨.polynomial 93, [98, 95, 97, 21, 22], ⟨136, true, (16367/100000)⟩⟩, ⟨.polynomial 112, [18, 90, 65, 11, 42], ⟨47, true, (75153/500000)⟩⟩, ⟨.polynomial 71, [14, 7, 105, 11, 43], ⟨249, true, (129131/250000)⟩⟩, ⟨.polynomial 94, [106, 43, 105, 9, 30], ⟨245, true, (182017/500000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (182017/500000)⟩, ⟨249, true, (129131/250000)⟩, ⟨47, true, (75153/500000)⟩, ⟨136, true, (16367/100000)⟩, ⟨236, true, (136889/1000000)⟩, ⟨239, true, (109917/250000)⟩, ⟨36, true, (160611/1000000)⟩, ⟨18, true, (163623/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨245, true, (182017/500000)⟩, ⟨249, true, (129131/250000)⟩, ⟨47, true, (75153/500000)⟩, ⟨136, true, (16367/100000)⟩, ⟨236, true, (136889/1000000)⟩, ⟨239, true, (109917/250000)⟩, ⟨36, true, (160611/1000000)⟩, ⟨18, true, (163623/1000000)⟩, ⟨169, true, (186923/500000)⟩, ⟨149, true, (17857/50000)⟩, ⟨145, true, (348911/1000000)⟩, ⟨139, true, (241111/500000)⟩, ⟨138, true, (91761/250000)⟩, ⟨349, true, (413903/1000000)⟩, ⟨347, true, (181017/500000)⟩, ⟨128, true, (517431/1000000)⟩, ⟨234, true, (10017/31250)⟩, ⟨69, true, (6634/15625)⟩, ⟨58, true, (102711/200000)⟩, ⟨45, true, (401817/1000000)⟩, ⟨457, true, (5029/31250)⟩, ⟨479, false, (117061/500000)⟩, ⟨347, false, (90003/200000)⟩, ⟨237, true, (341847/1000000)⟩, ⟨78, true, (30421/125000)⟩, ⟨67, true, (104851/500000)⟩, ⟨37, true, (154471/500000)⟩, ⟨146, false, (365149/1000000)⟩, ⟨126, true, (78297/250000)⟩, ⟨179, true, (135059/1000000)⟩, ⟨378, false, (463011/1000000)⟩, ⟨469, true, (227903/1000000)⟩, ⟨146, true, (120917/500000)⟩, ⟨134, false, (3263/5000)⟩, ⟨123, true, (79943/250000)⟩, ⟨28, true, (97963/250000)⟩, ⟨25, true, (406247/1000000)⟩, ⟨269, true, (181987/500000)⟩, ⟨26, true, (51463/250000)⟩, ⟨15, true, (100143/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 26, 27, 28, 29, 30, 31, 33, 39, 40, 42, 43, 45, 46, 56, 57, 58, 62, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 9, [73, 61, 71, 10, 48], ⟨148, true, (28271/125000)⟩⟩, ⟨.polynomial 10, [62, 10, 61, 0, 43], ⟨489, true, (117373/1000000)⟩⟩, ⟨.polynomial 95, [21, 59, 41, 62, 44], ⟨59, true, (25251/250000)⟩⟩, ⟨.polynomial 72, [80, 14, 78, 37, 49], ⟨13, true, (67653/500000)⟩⟩, ⟨.polynomial 12, [81, 13, 79, 77, 50], ⟨14, true, (15099/100000)⟩⟩, ⟨.polynomial 74, [0, 62, 80, 15, 46], ⟨15, true, (10059/100000)⟩⟩, ⟨.polynomial 75, [74, 35, 17, 65, 47], ⟨137, true, (127097/500000)⟩⟩, ⟨.polynomial 76, [39, 36, 66, 15, 48], ⟨167, true, (72947/500000)⟩⟩]
def state74 : List Endpoint := [⟨167, true, (72947/500000)⟩, ⟨137, true, (127097/500000)⟩, ⟨15, true, (10059/100000)⟩, ⟨14, true, (15099/100000)⟩, ⟨13, true, (67653/500000)⟩, ⟨59, true, (25251/250000)⟩, ⟨489, true, (117373/1000000)⟩, ⟨148, true, (28271/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 115, [82, 45, 25, 77, 48], ⟨689, true, (48557/250000)⟩⟩, ⟨.polynomial 114, [44, 70, 27, 80, 56], ⟨48, true, (219953/1000000)⟩⟩, ⟨.polynomial 116, [17, 79, 84, 25, 63], ⟨168, true, (112387/1000000)⟩⟩, ⟨.polynomial 78, [24, 67, 73, 71, 32], ⟨359, true, (50339/250000)⟩⟩, ⟨.polynomial 117, [46, 88, 5, 48, 35, 6, 63], ⟨127, true, (194577/1000000)⟩⟩, ⟨.polynomial 97, [27, 10, 75, 32, 26, 89, 64], ⟨479, true, (2042/15625)⟩⟩, ⟨.polynomial 16, [85, 31, 12, 52, 15, 88, 59], ⟨46, true, (219793/1000000)⟩⟩, ⟨.polynomial 80, [84, 41, 89, 38, 50, 80, 45], ⟨26, true, (209423/1000000)⟩⟩]
def state75 : List Endpoint := [⟨26, true, (209423/1000000)⟩, ⟨46, true, (219793/1000000)⟩, ⟨479, true, (2042/15625)⟩, ⟨127, true, (194577/1000000)⟩, ⟨359, true, (50339/250000)⟩, ⟨168, true, (112387/1000000)⟩, ⟨48, true, (219953/1000000)⟩, ⟨689, true, (48557/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 23, [52, 75, 86, 11, 92, 89, 58], ⟨27, true, (220347/1000000)⟩⟩, ⟨.polynomial 26, [93, 26, 73, 12, 14, 76, 59], ⟨79, true, (122569/1000000)⟩⟩, ⟨.polynomial 27, [74, 86, 80, 28, 6, 77, 59], ⟨357, true, (3421/15625)⟩⟩, ⟨.polynomial 109, [15, 75, 30, 95, 94, 0, 68], ⟨157, true, (95191/1000000)⟩⟩, ⟨.polynomial 100, [19, 1, 32, 40, 86, 0, 53], ⟨578, true, (89977/500000)⟩⟩, ⟨.polynomial 34, [37, 29, 94, 84, 55, 52, 54], ⟨269, true, (18597/50000)⟩⟩, ⟨.polynomial 119, [11, 8, 80, 51, 21, 77, 49], ⟨789, true, (2066/15625)⟩⟩, ⟨.polynomial 36, [6, 99, 93], ⟨25, true, (406347/1000000)⟩⟩]
def state76 : List Endpoint := [⟨25, true, (406347/1000000)⟩, ⟨789, true, (2066/15625)⟩, ⟨269, true, (18597/50000)⟩, ⟨578, true, (89977/500000)⟩, ⟨157, true, (95191/1000000)⟩, ⟨357, true, (3421/15625)⟩, ⟨79, true, (122569/1000000)⟩, ⟨27, true, (220347/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 37, [8, 98, 93], ⟨28, true, (395423/1000000)⟩⟩, ⟨.polynomial 101, [31, 10, 92], ⟨34, true, (118351/250000)⟩⟩, ⟨.polynomial 40, [52, 8, 88], ⟨39, true, (524511/1000000)⟩⟩, ⟨.polynomial 41, [29, 103, 47], ⟨45, true, (202117/500000)⟩⟩, ⟨.polynomial 42, [30, 10, 14], ⟨49, true, (403563/1000000)⟩⟩, ⟨.polynomial 103, [54, 11, 84], ⟨69, true, (425271/1000000)⟩⟩, ⟨.polynomial 43, [54, 12, 7], ⟨89, true, (498161/1000000)⟩⟩, ⟨.polynomial 104, [35, 103, 98], ⟨234, true, (322889/1000000)⟩⟩]
def state77 : List Endpoint := [⟨234, true, (322889/1000000)⟩, ⟨89, true, (498161/1000000)⟩, ⟨69, true, (425271/1000000)⟩, ⟨49, true, (403563/1000000)⟩, ⟨45, true, (202117/500000)⟩, ⟨39, true, (524511/1000000)⟩, ⟨34, true, (118351/250000)⟩, ⟨28, true, (395423/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 118, [60, 101, 21], ⟨128, true, (20743/40000)⟩⟩, ⟨.polynomial 84, [55, 95, 54], ⟨349, false, (591137/1000000)⟩⟩, ⟨.polynomial 46, [27, 96, 63], ⟨139, true, (482253/1000000)⟩⟩, ⟨.polynomial 48, [55, 94, 15], ⟨145, true, (349119/1000000)⟩⟩, ⟨.polynomial 86, [28, 65, 91], ⟨169, true, (373953/1000000)⟩⟩, ⟨.polynomial 52, [5], ⟨123, true, (322889/1000000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (650881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [93, 109, 115, 22, 29, 110, 100], ⟨478, true, (68361/500000)⟩⟩]
def state78 : List Endpoint := [⟨478, true, (68361/500000)⟩, ⟨134, false, (650881/1000000)⟩, ⟨123, true, (322889/1000000)⟩, ⟨169, true, (373953/1000000)⟩, ⟨145, true, (349119/1000000)⟩, ⟨139, true, (482253/1000000)⟩, ⟨349, false, (591137/1000000)⟩, ⟨128, true, (20743/40000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨478, true, (68361/500000)⟩, ⟨134, false, (650881/1000000)⟩, ⟨123, true, (322889/1000000)⟩, ⟨169, true, (373953/1000000)⟩, ⟨145, true, (349119/1000000)⟩, ⟨139, true, (482253/1000000)⟩, ⟨349, false, (591137/1000000)⟩, ⟨128, true, (20743/40000)⟩, ⟨234, true, (322889/1000000)⟩, ⟨89, true, (498161/1000000)⟩, ⟨69, true, (425271/1000000)⟩, ⟨49, true, (403563/1000000)⟩, ⟨45, true, (202117/500000)⟩, ⟨39, true, (524511/1000000)⟩, ⟨34, true, (118351/250000)⟩, ⟨28, true, (395423/1000000)⟩, ⟨25, true, (406347/1000000)⟩, ⟨789, true, (2066/15625)⟩, ⟨269, true, (18597/50000)⟩, ⟨578, true, (89977/500000)⟩, ⟨157, true, (95191/1000000)⟩, ⟨357, true, (3421/15625)⟩, ⟨79, true, (122569/1000000)⟩, ⟨26, true, (209423/1000000)⟩, ⟨46, true, (219793/1000000)⟩, ⟨479, true, (2042/15625)⟩, ⟨127, true, (194577/1000000)⟩, ⟨48, true, (219953/1000000)⟩, ⟨689, true, (48557/250000)⟩, ⟨137, true, (127097/500000)⟩, ⟨15, true, (10059/100000)⟩, ⟨14, true, (15099/100000)⟩, ⟨13, true, (67653/500000)⟩, ⟨489, true, (117373/1000000)⟩, ⟨148, true, (28271/125000)⟩, ⟨245, true, (182017/500000)⟩, ⟨249, true, (129131/250000)⟩, ⟨47, true, (75153/500000)⟩, ⟨136, true, (16367/100000)⟩, ⟨239, true, (109917/250000)⟩, ⟨36, true, (160611/1000000)⟩, ⟨18, true, (163623/1000000)⟩, ⟨347, true, (181017/500000)⟩, ⟨347, false, (90003/200000)⟩, ⟨237, true, (341847/1000000)⟩, ⟨37, true, (154471/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 54, 62, 63, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 75, 80, 23, 12, 35, 67], ⟨456, true, (37817/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 76, 81, 24, 32, 80, 35], ⟨146, true, (6069/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [61, 77, 82, 25, 13, 38, 35], ⟨469, true, (230467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [62, 78, 83, 26, 44, 10], ⟨168, true, (4503/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [61, 25, 86, 49, 60, 54], ⟨378, false, (231283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 26, 87, 50, 86, 10, 68], ⟨179, true, (135079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 76, 86, 46, 43, 48, 6], ⟨467, true, (177003/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 35, 25, 82, 90, 48, 88], ⟨16, true, (61641/500000)⟩⟩]
def state79 : List Endpoint := [⟨16, true, (61641/500000)⟩, ⟨467, true, (177003/1000000)⟩, ⟨179, true, (135079/1000000)⟩, ⟨378, false, (231283/500000)⟩, ⟨168, true, (4503/40000)⟩, ⟨469, true, (230467/1000000)⟩, ⟨146, true, (6069/25000)⟩, ⟨456, true, (37817/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 6, 46, 81, 57, 55], ⟨169, false, (133531/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [52, 2, 80, 82, 23, 54], ⟨36, true, (161679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [53, 3, 81, 83, 18, 54], ⟨236, true, (68687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [54, 4, 82, 84, 13, 90, 37], ⟨126, true, (315979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [55, 5, 83, 85, 86, 41], ⟨136, true, (163677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [56, 6, 84, 86, 14, 78], ⟨146, false, (4533/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [61, 8, 39, 79, 28, 46, 27], ⟨37, true, (62487/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 9, 40, 80, 39, 7, 25], ⟨67, true, (106127/500000)⟩⟩]
def state80 : List Endpoint := [⟨67, true, (106127/500000)⟩, ⟨37, true, (62487/200000)⟩, ⟨146, false, (4533/12500)⟩, ⟨136, true, (163677/1000000)⟩, ⟨126, true, (315979/1000000)⟩, ⟨236, true, (68687/500000)⟩, ⟨36, true, (161679/1000000)⟩, ⟨169, false, (133531/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [63, 10, 41, 81, 43, 57, 25], ⟨78, true, (247401/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [64, 11, 42, 82, 25, 19, 56], ⟨237, true, (346387/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [65, 12, 43, 83, 19, 24], ⟨347, false, (448631/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [66, 13, 44, 84, 93, 24], ⟨137, true, (15889/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [67, 14, 45, 85, 67], ⟨479, false, (117051/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [68, 15, 46, 86, 19, 24], ⟨167, true, (36549/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 83, 16, 0, 26, 21, 88], ⟨457, true, (80947/500000)⟩⟩, ⟨.polynomial 106, [13, 47, 96], ⟨34, true, (59309/125000)⟩⟩]
def state81 : List Endpoint := [⟨34, true, (59309/125000)⟩, ⟨457, true, (80947/500000)⟩, ⟨167, true, (36549/250000)⟩, ⟨479, false, (117051/500000)⟩, ⟨137, true, (15889/62500)⟩, ⟨347, false, (448631/1000000)⟩, ⟨237, true, (346387/1000000)⟩, ⟨78, true, (247401/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨34, true, (59309/125000)⟩, ⟨457, true, (80947/500000)⟩, ⟨167, true, (36549/250000)⟩, ⟨479, false, (117051/500000)⟩, ⟨137, true, (15889/62500)⟩, ⟨347, false, (448631/1000000)⟩, ⟨237, true, (346387/1000000)⟩, ⟨78, true, (247401/1000000)⟩, ⟨67, true, (106127/500000)⟩, ⟨37, true, (62487/200000)⟩, ⟨146, false, (4533/12500)⟩, ⟨136, true, (163677/1000000)⟩, ⟨126, true, (315979/1000000)⟩, ⟨236, true, (68687/500000)⟩, ⟨467, true, (177003/1000000)⟩, ⟨179, true, (135079/1000000)⟩, ⟨378, false, (231283/500000)⟩, ⟨168, true, (4503/40000)⟩, ⟨469, true, (230467/1000000)⟩, ⟨146, true, (6069/25000)⟩, ⟨456, true, (37817/200000)⟩, ⟨134, false, (650881/1000000)⟩, ⟨123, true, (322889/1000000)⟩, ⟨28, true, (395423/1000000)⟩, ⟨25, true, (406347/1000000)⟩, ⟨789, true, (2066/15625)⟩, ⟨269, true, (18597/50000)⟩, ⟨578, true, (89977/500000)⟩, ⟨157, true, (95191/1000000)⟩, ⟨79, true, (122569/1000000)⟩, ⟨26, true, (209423/1000000)⟩, ⟨479, true, (2042/15625)⟩, ⟨15, true, (10059/100000)⟩, ⟨14, true, (15099/100000)⟩, ⟨47, true, (75153/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 26, 39, 40, 41, 42, 43, 44, 46, 47, 49, 54, 55, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 56, [34, 71, 1], ⟨45, true, (1013/2500)⟩⟩, ⟨.polynomial 57, [72, 8, 28], ⟨58, true, (104071/200000)⟩⟩, ⟨.polynomial 58, [10, 31, 52], ⟨69, true, (427823/1000000)⟩⟩, ⟨.polynomial 88, [10, 32, 28], ⟨89, true, (251097/500000)⟩⟩, ⟨.polynomial 89, [17, 71, 66], ⟨234, true, (161687/500000)⟩⟩, ⟨.polynomial 60, [17, 69, 22], ⟨128, true, (260777/500000)⟩⟩, ⟨.polynomial 61, [68, 66, 20], ⟨347, true, (363003/1000000)⟩⟩, ⟨.polynomial 62, [69, 65, 25], ⟨349, true, (416467/1000000)⟩⟩]
def state82 : List Endpoint := [⟨349, true, (416467/1000000)⟩, ⟨347, true, (363003/1000000)⟩, ⟨128, true, (260777/500000)⟩, ⟨234, true, (161687/500000)⟩, ⟨89, true, (251097/500000)⟩, ⟨69, true, (427823/1000000)⟩, ⟨58, true, (104071/200000)⟩, ⟨45, true, (1013/2500)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 91, [19, 67, 25], ⟨138, true, (92313/250000)⟩⟩, ⟨.polynomial 63, [13, 66, 24], ⟨139, true, (482303/1000000)⟩⟩, ⟨.polynomial 66, [11, 64, 38], ⟨145, true, (70017/200000)⟩⟩, ⟨.polynomial 67, [65, 42, 26], ⟨149, true, (358767/1000000)⟩⟩, ⟨.polynomial 68, [14, 27, 62], ⟨169, true, (14971/40000)⟩⟩, ⟨.polynomial 3, [85, 9, 36, 83, 60], ⟨18, true, (82803/500000)⟩⟩, ⟨.polynomial 107, [14, 74, 23, 76, 19], ⟨36, true, (163123/1000000)⟩⟩, ⟨.polynomial 70, [10, 5, 37, 7, 36], ⟨239, true, (446221/1000000)⟩⟩]
def state83 : List Endpoint := [⟨239, true, (446221/1000000)⟩, ⟨36, true, (163123/1000000)⟩, ⟨18, true, (82803/500000)⟩, ⟨169, true, (14971/40000)⟩, ⟨149, true, (358767/1000000)⟩, ⟨145, true, (70017/200000)⟩, ⟨139, true, (482303/1000000)⟩, ⟨138, true, (92313/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 92, [11, 76, 22, 78, 21], ⟨236, true, (138839/1000000)⟩⟩, ⟨.polynomial 93, [80, 77, 79, 21, 22], ⟨136, true, (41047/250000)⟩⟩, ⟨.polynomial 112, [18, 72, 51, 11, 39], ⟨47, true, (76001/500000)⟩⟩, ⟨.polynomial 71, [14, 7, 87, 11, 40], ⟨249, true, (8162/15625)⟩⟩, ⟨.polynomial 94, [88, 40, 87, 9, 30], ⟨245, true, (74041/200000)⟩⟩, ⟨.polynomial 9, [89, 77, 87, 10, 64], ⟨148, true, (226671/1000000)⟩⟩, ⟨.polynomial 10, [78, 10, 77, 0, 59], ⟨489, true, (117801/1000000)⟩⟩, ⟨.polynomial 95, [22, 75, 55, 78, 60], ⟨59, true, (50887/500000)⟩⟩]
def state84 : List Endpoint := [⟨59, true, (50887/500000)⟩, ⟨489, true, (117801/1000000)⟩, ⟨148, true, (226671/1000000)⟩, ⟨245, true, (74041/200000)⟩, ⟨249, true, (8162/15625)⟩, ⟨47, true, (76001/500000)⟩, ⟨136, true, (41047/250000)⟩, ⟨236, true, (138839/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 72, [96, 14, 94, 46, 65], ⟨13, true, (27169/200000)⟩⟩, ⟨.polynomial 12, [97, 13, 95, 93, 66], ⟨14, true, (30253/200000)⟩⟩, ⟨.polynomial 74, [0, 78, 96, 15, 62], ⟨15, true, (100881/1000000)⟩⟩, ⟨.polynomial 75, [90, 42, 17, 81, 63], ⟨137, true, (127117/500000)⟩⟩, ⟨.polynomial 76, [47, 43, 82, 15, 64], ⟨167, true, (146261/1000000)⟩⟩, ⟨.polynomial 115, [98, 55, 26, 93, 64], ⟨689, true, (19699/100000)⟩⟩, ⟨.polynomial 114, [53, 86, 28, 96, 72], ⟨48, true, (222681/1000000)⟩⟩, ⟨.polynomial 116, [17, 95, 100, 25, 79], ⟨168, true, (56697/500000)⟩⟩]
def state85 : List Endpoint := [⟨168, true, (56697/500000)⟩, ⟨48, true, (222681/1000000)⟩, ⟨689, true, (19699/100000)⟩, ⟨167, true, (146261/1000000)⟩, ⟨137, true, (127117/500000)⟩, ⟨15, true, (100881/1000000)⟩, ⟨14, true, (30253/200000)⟩, ⟨13, true, (27169/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 78, [24, 83, 89, 87, 35], ⟨359, true, (25299/125000)⟩⟩, ⟨.polynomial 117, [55, 104, 5, 57, 39, 6, 79], ⟨127, true, (19561/100000)⟩⟩, ⟨.polynomial 97, [27, 10, 91, 33, 26, 105, 80], ⟨479, true, (13177/100000)⟩⟩, ⟨.polynomial 16, [101, 32, 12, 65, 15, 104, 75], ⟨46, true, (4441/20000)⟩⟩, ⟨.polynomial 80, [100, 45, 105, 42, 59, 96, 52], ⟨26, true, (105979/500000)⟩⟩, ⟨.polynomial 23, [61, 91, 102, 11, 108, 105, 74], ⟨27, true, (110211/500000)⟩⟩, ⟨.polynomial 26, [109, 26, 89, 12, 14, 92, 75], ⟨79, true, (123107/1000000)⟩⟩, ⟨.polynomial 27, [90, 102, 96, 28, 6, 93, 75], ⟨357, true, (219389/1000000)⟩⟩]
def state86 : List Endpoint := [⟨357, true, (219389/1000000)⟩, ⟨79, true, (123107/1000000)⟩, ⟨27, true, (110211/500000)⟩, ⟨26, true, (105979/500000)⟩, ⟨46, true, (4441/20000)⟩, ⟨479, true, (13177/100000)⟩, ⟨127, true, (19561/100000)⟩, ⟨359, true, (25299/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 109, [15, 91, 30, 111, 110, 0, 84], ⟨157, true, (5957/62500)⟩⟩, ⟨.polynomial 100, [19, 1, 32, 42, 102, 0, 62], ⟨578, true, (36373/200000)⟩⟩, ⟨.polynomial 34, [37, 29, 110, 100, 64, 60, 63], ⟨269, true, (94281/250000)⟩⟩, ⟨.polynomial 119, [11, 8, 96, 58, 21, 93, 53], ⟨789, true, (66987/500000)⟩⟩, ⟨.polynomial 36, [6, 115, 109], ⟨25, true, (203211/500000)⟩⟩, ⟨.polynomial 37, [8, 114, 109], ⟨28, true, (198979/500000)⟩⟩, ⟨.polynomial 101, [31, 10, 108], ⟨34, true, (478173/1000000)⟩⟩, ⟨.polynomial 40, [56, 8, 104], ⟨39, true, (264271/500000)⟩⟩]
def state87 : List Endpoint := [⟨39, true, (264271/500000)⟩, ⟨34, true, (478173/1000000)⟩, ⟨28, true, (198979/500000)⟩, ⟨25, true, (203211/500000)⟩, ⟨789, true, (66987/500000)⟩, ⟨269, true, (94281/250000)⟩, ⟨578, true, (36373/200000)⟩, ⟨157, true, (5957/62500)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨39, true, (264271/500000)⟩, ⟨34, true, (478173/1000000)⟩, ⟨28, true, (198979/500000)⟩, ⟨25, true, (203211/500000)⟩, ⟨789, true, (66987/500000)⟩, ⟨269, true, (94281/250000)⟩, ⟨578, true, (36373/200000)⟩, ⟨157, true, (5957/62500)⟩, ⟨357, true, (219389/1000000)⟩, ⟨79, true, (123107/1000000)⟩, ⟨27, true, (110211/500000)⟩, ⟨26, true, (105979/500000)⟩, ⟨46, true, (4441/20000)⟩, ⟨479, true, (13177/100000)⟩, ⟨127, true, (19561/100000)⟩, ⟨359, true, (25299/125000)⟩, ⟨168, true, (56697/500000)⟩, ⟨48, true, (222681/1000000)⟩, ⟨689, true, (19699/100000)⟩, ⟨167, true, (146261/1000000)⟩, ⟨137, true, (127117/500000)⟩, ⟨15, true, (100881/1000000)⟩, ⟨14, true, (30253/200000)⟩, ⟨13, true, (27169/200000)⟩, ⟨489, true, (117801/1000000)⟩, ⟨148, true, (226671/1000000)⟩, ⟨245, true, (74041/200000)⟩, ⟨249, true, (8162/15625)⟩, ⟨47, true, (76001/500000)⟩, ⟨136, true, (41047/250000)⟩, ⟨236, true, (138839/1000000)⟩, ⟨239, true, (446221/1000000)⟩, ⟨36, true, (163123/1000000)⟩, ⟨18, true, (82803/500000)⟩, ⟨347, true, (363003/1000000)⟩, ⟨457, true, (80947/500000)⟩, ⟨479, false, (117051/500000)⟩, ⟨347, false, (448631/1000000)⟩, ⟨237, true, (346387/1000000)⟩, ⟨78, true, (247401/1000000)⟩, ⟨67, true, (106127/500000)⟩, ⟨37, true, (62487/200000)⟩, ⟨126, true, (315979/1000000)⟩, ⟨179, true, (135079/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 41, 49, 51, 53, 54, 55, 56, 57, 60, 63, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 41, [28, 80, 35], ⟨45, true, (25431/62500)⟩⟩, ⟨.polynomial 42, [29, 10, 14], ⟨49, true, (406879/1000000)⟩⟩, ⟨.polynomial 103, [42, 11, 61], ⟨69, true, (428361/1000000)⟩⟩, ⟨.polynomial 43, [42, 12, 7], ⟨89, true, (252241/500000)⟩⟩, ⟨.polynomial 104, [34, 80, 75], ⟨234, true, (324839/1000000)⟩⟩, ⟨.polynomial 118, [47, 78, 21], ⟨128, true, (522373/1000000)⟩⟩, ⟨.polynomial 84, [43, 72, 42], ⟨349, false, (589733/1000000)⟩⟩, ⟨.polynomial 46, [27, 73, 50], ⟨139, true, (482313/1000000)⟩⟩]
def state88 : List Endpoint := [⟨139, true, (482313/1000000)⟩, ⟨349, false, (589733/1000000)⟩, ⟨128, true, (522373/1000000)⟩, ⟨234, true, (324839/1000000)⟩, ⟨89, true, (252241/500000)⟩, ⟨69, true, (428361/1000000)⟩, ⟨49, true, (406879/1000000)⟩, ⟨45, true, (25431/62500)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 48, [43, 71, 15], ⟨145, true, (175103/500000)⟩⟩, ⟨.polynomial 86, [28, 52, 68], ⟨169, true, (18717/50000)⟩⟩, ⟨.polynomial 52, [5], ⟨123, true, (324839/1000000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (324897/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 86, 92, 22, 29, 87, 77], ⟨478, true, (137103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 86, 91, 24, 12, 39, 78], ⟨456, true, (190543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 87, 92, 25, 36, 91, 39], ⟨146, true, (243413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 88, 93, 26, 13, 42, 39], ⟨469, true, (46453/200000)⟩⟩]
def state89 : List Endpoint := [⟨469, true, (46453/200000)⟩, ⟨146, true, (243413/1000000)⟩, ⟨456, true, (190543/1000000)⟩, ⟨478, true, (137103/1000000)⟩, ⟨134, false, (324897/500000)⟩, ⟨123, true, (324839/1000000)⟩, ⟨169, true, (18717/50000)⟩, ⟨145, true, (175103/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [73, 89, 94, 27, 49, 10], ⟨168, true, (113529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 25, 97, 58, 71, 65], ⟨378, false, (231117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 26, 98, 59, 97, 10, 79], ⟨179, true, (67543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 87, 97, 51, 47, 53, 6], ⟨467, true, (35541/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [69, 38, 25, 93, 101, 53, 99], ⟨16, true, (62283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 6, 50, 92, 68, 66], ⟨169, false, (266841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [59, 2, 91, 93, 23, 63], ⟨36, true, (16389/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [60, 3, 92, 94, 18, 61], ⟨236, true, (139143/1000000)⟩⟩]
def state90 : List Endpoint := [⟨236, true, (139143/1000000)⟩, ⟨36, true, (16389/100000)⟩, ⟨169, false, (266841/500000)⟩, ⟨16, true, (62283/500000)⟩, ⟨467, true, (35541/200000)⟩, ⟨179, true, (67543/500000)⟩, ⟨378, false, (231117/500000)⟩, ⟨168, true, (113529/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [61, 4, 93, 95, 13, 101, 38], ⟨126, true, (317737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [62, 5, 94, 96, 97, 45], ⟨136, true, (16419/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [63, 6, 95, 97, 14, 89], ⟨146, false, (72223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [64, 7, 96, 98, 42, 91, 87], ⟨569, true, (13633/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [73, 9, 41, 91, 29, 51, 28], ⟨37, true, (157459/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [74, 10, 42, 92, 41, 8, 26], ⟨67, true, (53547/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 11, 43, 93, 47, 63, 26], ⟨78, true, (62619/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [76, 12, 44, 94, 26, 20, 62], ⟨237, true, (349263/1000000)⟩⟩]
def state91 : List Endpoint := [⟨237, true, (349263/1000000)⟩, ⟨78, true, (62619/250000)⟩, ⟨67, true, (53547/250000)⟩, ⟨37, true, (157459/500000)⟩, ⟨569, true, (13633/100000)⟩, ⟨146, false, (72223/200000)⟩, ⟨136, true, (16419/100000)⟩, ⟨126, true, (317737/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨237, true, (349263/1000000)⟩, ⟨78, true, (62619/250000)⟩, ⟨67, true, (53547/250000)⟩, ⟨37, true, (157459/500000)⟩, ⟨569, true, (13633/100000)⟩, ⟨146, false, (72223/200000)⟩, ⟨136, true, (16419/100000)⟩, ⟨126, true, (317737/1000000)⟩, ⟨236, true, (139143/1000000)⟩, ⟨36, true, (16389/100000)⟩, ⟨169, false, (266841/500000)⟩, ⟨467, true, (35541/200000)⟩, ⟨179, true, (67543/500000)⟩, ⟨378, false, (231117/500000)⟩, ⟨168, true, (113529/1000000)⟩, ⟨469, true, (46453/200000)⟩, ⟨146, true, (243413/1000000)⟩, ⟨456, true, (190543/1000000)⟩, ⟨134, false, (324897/500000)⟩, ⟨123, true, (324839/1000000)⟩, ⟨169, true, (18717/50000)⟩, ⟨145, true, (175103/500000)⟩, ⟨139, true, (482313/1000000)⟩, ⟨349, false, (589733/1000000)⟩, ⟨28, true, (198979/500000)⟩, ⟨25, true, (203211/500000)⟩, ⟨789, true, (66987/500000)⟩, ⟨269, true, (94281/250000)⟩, ⟨578, true, (36373/200000)⟩, ⟨157, true, (5957/62500)⟩, ⟨357, true, (219389/1000000)⟩, ⟨79, true, (123107/1000000)⟩, ⟨26, true, (105979/500000)⟩, ⟨46, true, (4441/20000)⟩, ⟨479, true, (13177/100000)⟩, ⟨15, true, (100881/1000000)⟩, ⟨14, true, (30253/200000)⟩, ⟨47, true, (76001/500000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨245, false, (651564050151/1000000000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 53, 54, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [39, 12, 34, 57, 18, 23], ⟨347, false, (111947/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [40, 13, 35, 58, 67, 23], ⟨137, true, (63561/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [41, 14, 36, 59, 41], ⟨479, false, (46819/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [42, 15, 37, 60, 19, 23], ⟨167, true, (146469/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 57, 16, 0, 25, 21, 62], ⟨457, true, (162511/1000000)⟩⟩, ⟨.polynomial 106, [14, 38, 70], ⟨34, true, (23947/50000)⟩⟩, ⟨.polynomial 56, [43, 80, 1], ⟨45, true, (407513/1000000)⟩⟩, ⟨.polynomial 57, [81, 8, 35], ⟨58, true, (525341/1000000)⟩⟩]
def state92 : List Endpoint := [⟨58, true, (525341/1000000)⟩, ⟨45, true, (407513/1000000)⟩, ⟨34, true, (23947/50000)⟩, ⟨457, true, (162511/1000000)⟩, ⟨167, true, (146469/1000000)⟩, ⟨479, false, (46819/200000)⟩, ⟨137, true, (63561/250000)⟩, ⟨347, false, (111947/250000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 58, [10, 39, 61], ⟨69, true, (86059/200000)⟩⟩, ⟨.polynomial 88, [10, 40, 35], ⟨89, true, (507557/1000000)⟩⟩, ⟨.polynomial 89, [18, 80, 75], ⟨234, true, (325143/1000000)⟩⟩, ⟨.polynomial 60, [18, 78, 25], ⟨128, true, (262133/500000)⟩⟩, ⟨.polynomial 61, [77, 75, 23], ⟨347, true, (72741/200000)⟩⟩, ⟨.polynomial 62, [78, 74, 28], ⟨349, true, (83653/200000)⟩⟩, ⟨.polynomial 91, [20, 76, 28], ⟨138, true, (370719/1000000)⟩⟩, ⟨.polynomial 63, [13, 75, 27], ⟨139, true, (48233/100000)⟩⟩]
def state93 : List Endpoint := [⟨139, true, (48233/100000)⟩, ⟨138, true, (370719/1000000)⟩, ⟨349, true, (83653/200000)⟩, ⟨347, true, (72741/200000)⟩, ⟨128, true, (262133/500000)⟩, ⟨234, true, (325143/1000000)⟩, ⟨89, true, (507557/1000000)⟩, ⟨69, true, (86059/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 66, [11, 73, 45], ⟨145, true, (350823/1000000)⟩⟩, ⟨.polynomial 67, [74, 51, 29], ⟨149, true, (22491/62500)⟩⟩, ⟨.polynomial 68, [14, 30, 71], ⟨169, true, (74911/200000)⟩⟩, ⟨.polynomial 3, [94, 9, 43, 92, 69], ⟨18, true, (20883/125000)⟩⟩, ⟨.polynomial 107, [14, 83, 23, 85, 19], ⟨36, true, (82437/500000)⟩⟩, ⟨.polynomial 70, [10, 5, 40, 7, 39], ⟨239, true, (225221/500000)⟩⟩, ⟨.polynomial 92, [11, 85, 22, 87, 21], ⟨236, true, (28013/200000)⟩⟩, ⟨.polynomial 93, [89, 86, 88, 21, 22], ⟨136, true, (164501/1000000)⟩⟩]
def state94 : List Endpoint := [⟨136, true, (164501/1000000)⟩, ⟨236, true, (28013/200000)⟩, ⟨239, true, (225221/500000)⟩, ⟨36, true, (82437/500000)⟩, ⟨18, true, (20883/125000)⟩, ⟨169, true, (74911/200000)⟩, ⟨149, true, (22491/62500)⟩, ⟨145, true, (350823/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 112, [18, 81, 60, 11, 42], ⟨47, true, (153213/1000000)⟩⟩, ⟨.polynomial 71, [14, 7, 96, 11, 43], ⟨249, true, (131563/250000)⟩⟩, ⟨.polynomial 94, [97, 43, 96, 9, 31], ⟨245, true, (37413/100000)⟩⟩, ⟨.polynomial 9, [98, 86, 96, 10, 73], ⟨148, true, (226987/1000000)⟩⟩, ⟨.polynomial 10, [87, 10, 86, 0, 68], ⟨489, true, (29521/250000)⟩⟩, ⟨.polynomial 95, [22, 84, 64, 87, 69], ⟨59, true, (51149/500000)⟩⟩, ⟨.polynomial 72, [105, 14, 103, 49, 74], ⟨13, true, (136179/1000000)⟩⟩, ⟨.polynomial 12, [106, 13, 104, 102, 75], ⟨14, true, (151449/1000000)⟩⟩]
def state95 : List Endpoint := [⟨14, true, (151449/1000000)⟩, ⟨13, true, (136179/1000000)⟩, ⟨59, true, (51149/500000)⟩, ⟨489, true, (29521/250000)⟩, ⟨148, true, (226987/1000000)⟩, ⟨245, true, (37413/100000)⟩, ⟨249, true, (131563/250000)⟩, ⟨47, true, (153213/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 74, [0, 87, 105, 15, 71], ⟨15, true, (101067/1000000)⟩⟩, ⟨.polynomial 75, [99, 45, 17, 90, 72], ⟨137, true, (254247/1000000)⟩⟩, ⟨.polynomial 76, [50, 46, 91, 15, 73], ⟨167, true, (9157/62500)⟩⟩, ⟨.polynomial 115, [107, 62, 26, 102, 73], ⟨689, true, (49719/250000)⟩⟩, ⟨.polynomial 114, [60, 95, 28, 105, 81], ⟨48, true, (7021/31250)⟩⟩, ⟨.polynomial 116, [17, 104, 109, 25, 88], ⟨168, true, (57041/500000)⟩⟩, ⟨.polynomial 78, [24, 92, 98, 96, 35], ⟨359, true, (25389/125000)⟩⟩, ⟨.polynomial 117, [58, 113, 5, 64, 39, 6, 88], ⟨127, true, (98131/500000)⟩⟩]
def state96 : List Endpoint := [⟨127, true, (98131/500000)⟩, ⟨359, true, (25389/125000)⟩, ⟨168, true, (57041/500000)⟩, ⟨48, true, (7021/31250)⟩, ⟨689, true, (49719/250000)⟩, ⟨167, true, (9157/62500)⟩, ⟨137, true, (254247/1000000)⟩, ⟨15, true, (101067/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 97, [27, 10, 100, 33, 26, 114, 89], ⟨479, true, (132519/1000000)⟩⟩, ⟨.polynomial 16, [110, 32, 12, 73, 15, 113, 84], ⟨46, true, (8947/40000)⟩⟩, ⟨.polynomial 80, [109, 45, 114, 42, 66, 105, 55], ⟨26, true, (106849/500000)⟩⟩, ⟨.polynomial 120, [16, 106, 60, 43, 113, 73, 42], ⟨256, true, (54377/200000)⟩⟩, ⟨.polynomial 23, [69, 101, 112, 12, 118, 115, 84], ⟨27, true, (110237/500000)⟩⟩, ⟨.polynomial 26, [119, 27, 99, 13, 15, 102, 85], ⟨79, true, (123469/1000000)⟩⟩, ⟨.polynomial 27, [100, 112, 106, 29, 7, 103, 85], ⟨357, true, (109841/500000)⟩⟩, ⟨.polynomial 108, [100, 30, 101, 63, 51, 104, 86], ⟨567, true, (36751/250000)⟩⟩]
def state97 : List Endpoint := [⟨567, true, (36751/250000)⟩, ⟨357, true, (109841/500000)⟩, ⟨79, true, (123469/1000000)⟩, ⟨27, true, (110237/500000)⟩, ⟨256, true, (54377/200000)⟩, ⟨26, true, (106849/500000)⟩, ⟨46, true, (8947/40000)⟩, ⟨479, true, (132519/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨567, true, (36751/250000)⟩, ⟨357, true, (109841/500000)⟩, ⟨79, true, (123469/1000000)⟩, ⟨27, true, (110237/500000)⟩, ⟨256, true, (54377/200000)⟩, ⟨26, true, (106849/500000)⟩, ⟨46, true, (8947/40000)⟩, ⟨479, true, (132519/1000000)⟩, ⟨127, true, (98131/500000)⟩, ⟨168, true, (57041/500000)⟩, ⟨48, true, (7021/31250)⟩, ⟨689, true, (49719/250000)⟩, ⟨167, true, (9157/62500)⟩, ⟨137, true, (254247/1000000)⟩, ⟨15, true, (101067/1000000)⟩, ⟨14, true, (151449/1000000)⟩, ⟨13, true, (136179/1000000)⟩, ⟨489, true, (29521/250000)⟩, ⟨148, true, (226987/1000000)⟩, ⟨245, true, (37413/100000)⟩, ⟨249, true, (131563/250000)⟩, ⟨47, true, (153213/1000000)⟩, ⟨136, true, (164501/1000000)⟩, ⟨236, true, (28013/200000)⟩, ⟨239, true, (225221/500000)⟩, ⟨36, true, (82437/500000)⟩, ⟨18, true, (20883/125000)⟩, ⟨169, true, (74911/200000)⟩, ⟨139, true, (48233/100000)⟩, ⟨138, true, (370719/1000000)⟩, ⟨347, true, (72741/200000)⟩, ⟨234, true, (325143/1000000)⟩, ⟨457, true, (162511/1000000)⟩, ⟨479, false, (46819/200000)⟩, ⟨347, false, (111947/250000)⟩, ⟨237, true, (349263/1000000)⟩, ⟨78, true, (62619/250000)⟩, ⟨67, true, (53547/250000)⟩, ⟨37, true, (157459/500000)⟩, ⟨146, false, (72223/200000)⟩, ⟨126, true, (317737/1000000)⟩, ⟨179, true, (67543/500000)⟩, ⟨469, true, (46453/200000)⟩, ⟨134, false, (324897/500000)⟩, ⟨123, true, (324839/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29362090673/62500000000)⟩, ⟨289, false, (867429/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 37, 43, 45, 47, 48, 49, 50, 51, 53, 55, 60, 63, 66, 67, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 109, [16, 60, 28, 80, 79, 1, 53], ⟨157, true, (47693/500000)⟩⟩, ⟨.polynomial 100, [19, 2, 30, 33, 71, 0, 44], ⟨578, true, (91553/500000)⟩⟩, ⟨.polynomial 34, [33, 29, 79, 69, 46, 44, 45], ⟨269, true, (47563/125000)⟩⟩, ⟨.polynomial 119, [12, 10, 65, 44, 21, 62, 42], ⟨789, true, (135111/1000000)⟩⟩, ⟨.polynomial 36, [7, 84, 78], ⟨25, true, (203237/500000)⟩⟩, ⟨.polynomial 37, [10, 83, 78], ⟨28, true, (199849/500000)⟩⟩, ⟨.polynomial 101, [31, 12, 77], ⟨34, true, (481549/1000000)⟩⟩, ⟨.polynomial 40, [45, 9, 73], ⟨39, true, (531387/1000000)⟩⟩]
def state98 : List Endpoint := [⟨39, true, (531387/1000000)⟩, ⟨34, true, (481549/1000000)⟩, ⟨28, true, (199849/500000)⟩, ⟨25, true, (203237/500000)⟩, ⟨789, true, (135111/1000000)⟩, ⟨269, true, (47563/125000)⟩, ⟨578, true, (91553/500000)⟩, ⟨157, true, (47693/500000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 41, [29, 88, 40], ⟨45, true, (102181/250000)⟩⟩, ⟨.polynomial 42, [30, 11, 16], ⟨49, true, (409201/1000000)⟩⟩, ⟨.polynomial 103, [47, 12, 69], ⟨69, true, (430657/1000000)⟩⟩, ⟨.polynomial 43, [47, 13, 7], ⟨89, true, (7954/15625)⟩⟩, ⟨.polynomial 104, [35, 88, 83], ⟨234, true, (65213/200000)⟩⟩, ⟨.polynomial 44, [87, 21, 12], ⟨125, true, (48081/125000)⟩⟩, ⟨.polynomial 118, [54, 87, 23], ⟨128, true, (524819/1000000)⟩⟩, ⟨.polynomial 84, [49, 81, 48], ⟨349, false, (588883/1000000)⟩⟩]
def state99 : List Endpoint := [⟨349, false, (588883/1000000)⟩, ⟨128, true, (524819/1000000)⟩, ⟨125, true, (48081/125000)⟩, ⟨234, true, (65213/200000)⟩, ⟨89, true, (7954/15625)⟩, ⟨69, true, (430657/1000000)⟩, ⟨49, true, (409201/1000000)⟩, ⟨45, true, (102181/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 46, [29, 82, 57], ⟨139, true, (482333/1000000)⟩⟩, ⟨.polynomial 48, [49, 80, 16], ⟨145, true, (350897/1000000)⟩⟩, ⟨.polynomial 86, [30, 59, 77], ⟨169, true, (187299/500000)⟩⟩, ⟨.polynomial 52, [6], ⟨123, true, (65213/200000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (649103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [79, 95, 101, 24, 31, 96, 86], ⟨478, true, (137381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [79, 95, 100, 27, 13, 41, 87], ⟨456, true, (47873/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 96, 101, 28, 38, 100, 41], ⟨146, true, (4877/20000)⟩⟩]
def state100 : List Endpoint := [⟨146, true, (4877/20000)⟩, ⟨456, true, (47873/250000)⟩, ⟨478, true, (137381/1000000)⟩, ⟨134, false, (649103/1000000)⟩, ⟨123, true, (65213/200000)⟩, ⟨169, true, (187299/500000)⟩, ⟨145, true, (350897/1000000)⟩, ⟨139, true, (482333/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 97, 102, 29, 14, 44, 41], ⟨469, true, (233479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [82, 98, 103, 30, 51, 10], ⟨168, true, (57087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [81, 27, 106, 64, 80, 75], ⟨378, false, (230999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 28, 107, 65, 106, 10, 88], ⟨179, true, (8443/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [82, 96, 106, 53, 49, 58, 6], ⟨467, true, (44553/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [79, 40, 26, 102, 110, 55, 108], ⟨16, true, (7843/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 6, 52, 101, 78, 76], ⟨169, false, (106681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [65, 2, 100, 102, 24, 69], ⟨36, true, (20677/125000)⟩⟩]
def state101 : List Endpoint := [⟨36, true, (20677/125000)⟩, ⟨169, false, (106681/200000)⟩, ⟨16, true, (7843/62500)⟩, ⟨467, true, (44553/250000)⟩, ⟨179, true, (8443/62500)⟩, ⟨378, false, (230999/500000)⟩, ⟨168, true, (57087/500000)⟩, ⟨469, true, (233479/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨36, true, (20677/125000)⟩, ⟨169, false, (106681/200000)⟩, ⟨16, true, (7843/62500)⟩, ⟨467, true, (44553/250000)⟩, ⟨179, true, (8443/62500)⟩, ⟨378, false, (230999/500000)⟩, ⟨168, true, (57087/500000)⟩, ⟨469, true, (233479/1000000)⟩, ⟨146, true, (4877/20000)⟩, ⟨456, true, (47873/250000)⟩, ⟨134, false, (649103/1000000)⟩, ⟨123, true, (65213/200000)⟩, ⟨169, true, (187299/500000)⟩, ⟨145, true, (350897/1000000)⟩, ⟨139, true, (482333/1000000)⟩, ⟨349, false, (588883/1000000)⟩, ⟨125, true, (48081/125000)⟩, ⟨234, true, (65213/200000)⟩, ⟨89, true, (7954/15625)⟩, ⟨69, true, (430657/1000000)⟩, ⟨39, true, (531387/1000000)⟩, ⟨34, true, (481549/1000000)⟩, ⟨28, true, (199849/500000)⟩, ⟨25, true, (203237/500000)⟩, ⟨789, true, (135111/1000000)⟩, ⟨269, true, (47563/125000)⟩, ⟨578, true, (91553/500000)⟩, ⟨157, true, (47693/500000)⟩, ⟨567, true, (36751/250000)⟩, ⟨357, true, (109841/500000)⟩, ⟨79, true, (123469/1000000)⟩, ⟨256, true, (54377/200000)⟩, ⟨46, true, (8947/40000)⟩, ⟨479, true, (132519/1000000)⟩, ⟨127, true, (98131/500000)⟩, ⟨48, true, (7021/31250)⟩, ⟨15, true, (101067/1000000)⟩, ⟨14, true, (151449/1000000)⟩, ⟨13, true, (136179/1000000)⟩, ⟨47, true, (153213/1000000)⟩, ⟨239, true, (225221/500000)⟩, ⟨18, true, (20883/125000)⟩, ⟨347, false, (111947/250000)⟩, ⟨237, true, (349263/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨29, false, (5544827855579/11000000000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 42, 46, 47, 48, 53, 56, 58, 66, 67, 77, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [42, 3, 65, 67, 17, 43], ⟨236, true, (140257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 4, 66, 68, 12, 74, 35], ⟨126, true, (159429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [44, 5, 67, 69, 12, 61], ⟨146, false, (360167/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [48, 7, 36, 62, 24, 41, 23], ⟨37, true, (39581/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 8, 37, 63, 36, 6, 23], ⟨67, true, (26949/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [50, 9, 38, 64, 40, 46, 23], ⟨78, true, (252717/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [51, 10, 39, 65, 23, 17, 46], ⟨237, true, (87773/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, true⟩, [52, 11, 40, 66, 17, 22], ⟨347, false, (13977/31250)⟩⟩]
def state102 : List Endpoint := [⟨347, false, (13977/31250)⟩, ⟨237, true, (87773/250000)⟩, ⟨78, true, (252717/1000000)⟩, ⟨67, true, (26949/125000)⟩, ⟨37, true, (39581/125000)⟩, ⟨146, false, (360167/1000000)⟩, ⟨126, true, (159429/500000)⟩, ⟨236, true, (140257/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [53, 12, 41, 67, 76, 22], ⟨137, true, (1017/4000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [54, 13, 42, 68, 54], ⟨479, false, (234093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [55, 14, 43, 69, 18, 22], ⟨167, true, (146649/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 66, 15, 0, 24, 20, 71], ⟨457, true, (40727/250000)⟩⟩, ⟨.polynomial 106, [12, 44, 79], ⟨34, true, (482091/1000000)⟩⟩, ⟨.polynomial 56, [52, 89, 1], ⟨45, true, (409121/1000000)⟩⟩, ⟨.polynomial 111, [90, 9, 42], ⟨56, true, (113899/250000)⟩⟩, ⟨.polynomial 57, [91, 9, 41], ⟨58, true, (528823/1000000)⟩⟩]
def state103 : List Endpoint := [⟨58, true, (528823/1000000)⟩, ⟨56, true, (113899/250000)⟩, ⟨45, true, (409121/1000000)⟩, ⟨34, true, (482091/1000000)⟩, ⟨457, true, (40727/250000)⟩, ⟨167, true, (146649/1000000)⟩, ⟨479, false, (234093/1000000)⟩, ⟨137, true, (1017/4000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 58, [11, 46, 71], ⟨69, true, (432061/1000000)⟩⟩, ⟨.polynomial 88, [11, 47, 41], ⟨89, true, (511297/1000000)⟩⟩, ⟨.polynomial 89, [17, 90, 85], ⟨234, true, (326257/1000000)⟩⟩, ⟨.polynomial 60, [17, 88, 25], ⟨128, true, (32877/62500)⟩⟩, ⟨.polynomial 61, [87, 85, 23], ⟨347, true, (91053/250000)⟩⟩, ⟨.polynomial 62, [88, 84, 28], ⟨349, true, (419479/1000000)⟩⟩, ⟨.polynomial 90, [51, 13, 49], ⟨135, true, (284659/500000)⟩⟩, ⟨.polynomial 63, [14, 85, 27], ⟨139, true, (241169/500000)⟩⟩]
def state104 : List Endpoint := [⟨139, true, (241169/500000)⟩, ⟨135, true, (284659/500000)⟩, ⟨349, true, (419479/1000000)⟩, ⟨347, true, (91053/250000)⟩, ⟨128, true, (32877/62500)⟩, ⟨234, true, (326257/1000000)⟩, ⟨89, true, (511297/1000000)⟩, ⟨69, true, (432061/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 66, [12, 83, 51], ⟨145, true, (175647/500000)⟩⟩, ⟨.polynomial 67, [84, 58, 29], ⟨149, true, (360607/1000000)⟩⟩, ⟨.polynomial 68, [15, 30, 81], ⟨169, true, (374737/1000000)⟩⟩, ⟨.polynomial 3, [104, 9, 49, 102, 79], ⟨18, true, (6723/40000)⟩⟩, ⟨.polynomial 107, [15, 93, 24, 95, 20], ⟨36, true, (83041/500000)⟩⟩, ⟨.polynomial 70, [10, 5, 40, 7, 39], ⟨239, true, (453153/1000000)⟩⟩, ⟨.polynomial 92, [11, 95, 23, 97, 22], ⟨236, true, (140841/1000000)⟩⟩, ⟨.polynomial 112, [18, 90, 68, 10, 41], ⟨47, true, (154049/1000000)⟩⟩]
def state105 : List Endpoint := [⟨47, true, (154049/1000000)⟩, ⟨236, true, (140841/1000000)⟩, ⟨239, true, (453153/1000000)⟩, ⟨36, true, (83041/500000)⟩, ⟨18, true, (6723/40000)⟩, ⟨169, true, (374737/1000000)⟩, ⟨149, true, (360607/1000000)⟩, ⟨145, true, (175647/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨47, true, (154049/1000000)⟩, ⟨236, true, (140841/1000000)⟩, ⟨239, true, (453153/1000000)⟩, ⟨36, true, (83041/500000)⟩, ⟨18, true, (6723/40000)⟩, ⟨169, true, (374737/1000000)⟩, ⟨149, true, (360607/1000000)⟩, ⟨145, true, (175647/500000)⟩, ⟨139, true, (241169/500000)⟩, ⟨135, true, (284659/500000)⟩, ⟨349, true, (419479/1000000)⟩, ⟨347, true, (91053/250000)⟩, ⟨128, true, (32877/62500)⟩, ⟨234, true, (326257/1000000)⟩, ⟨69, true, (432061/1000000)⟩, ⟨58, true, (528823/1000000)⟩, ⟨56, true, (113899/250000)⟩, ⟨45, true, (409121/1000000)⟩, ⟨457, true, (40727/250000)⟩, ⟨479, false, (234093/1000000)⟩, ⟨347, false, (13977/31250)⟩, ⟨237, true, (87773/250000)⟩, ⟨37, true, (39581/125000)⟩, ⟨146, false, (360167/1000000)⟩, ⟨126, true, (159429/500000)⟩, ⟨467, true, (44553/250000)⟩, ⟨179, true, (8443/62500)⟩, ⟨378, false, (230999/500000)⟩, ⟨469, true, (233479/1000000)⟩, ⟨146, true, (4877/20000)⟩, ⟨456, true, (47873/250000)⟩, ⟨134, false, (649103/1000000)⟩, ⟨123, true, (65213/200000)⟩, ⟨125, true, (48081/125000)⟩, ⟨28, true, (199849/500000)⟩, ⟨25, true, (203237/500000)⟩, ⟨269, true, (47563/125000)⟩, ⟨357, true, (109841/500000)⟩, ⟨256, true, (54377/200000)⟩, ⟨15, true, (101067/1000000)⟩, ⟨26, false, (377571/1000000)⟩, ⟨149, false, (462181/1000000)⟩, ⟨145, false, (462181/1000000)⟩, ⟨129, false, (151589213147/275000000000)⟩, ⟨258, false, (51068767973/62500000000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨35, false, (860279/1000000)⟩, ⟨28, false, (140892585243/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537819/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 24, 25, 28, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 48, 54, 55, 57, 61, 63, 68, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 94, [67, 30, 66, 7, 23], ⟨245, true, (188327/500000)⟩⟩, ⟨.polynomial 95, [18, 52, 40, 55, 43], ⟨59, true, (102659/1000000)⟩⟩, ⟨.polynomial 72, [73, 10, 71, 34, 45], ⟨13, true, (136387/1000000)⟩⟩, ⟨.polynomial 12, [74, 9, 72, 70, 46], ⟨14, true, (6063/40000)⟩⟩, ⟨.polynomial 75, [66, 30, 12, 57, 45], ⟨137, true, (254251/1000000)⟩⟩, ⟨.polynomial 76, [34, 31, 58, 10, 46], ⟨167, true, (146677/1000000)⟩⟩, ⟨.polynomial 113, [22, 69, 74, 44, 46], ⟨568, true, (89593/500000)⟩⟩, ⟨.polynomial 115, [75, 43, 21, 70, 47], ⟨689, true, (200143/1000000)⟩⟩]
def state106 : List Endpoint := [⟨689, true, (200143/1000000)⟩, ⟨568, true, (89593/500000)⟩, ⟨167, true, (146677/1000000)⟩, ⟨137, true, (254251/1000000)⟩, ⟨14, true, (6063/40000)⟩, ⟨13, true, (136387/1000000)⟩, ⟨59, true, (102659/1000000)⟩, ⟨245, true, (188327/500000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 114, [42, 63, 23, 73, 52], ⟨48, true, (226059/1000000)⟩⟩, ⟨.polynomial 116, [13, 72, 77, 21, 57], ⟨168, true, (114541/1000000)⟩⟩, ⟨.polynomial 78, [20, 60, 66, 64, 29], ⟨359, true, (50899/250000)⟩⟩, ⟨.polynomial 97, [22, 9, 67, 28, 21, 81, 58], ⟨479, true, (133037/1000000)⟩⟩, ⟨.polynomial 80, [75, 34, 80, 33, 46, 71, 39], ⟨26, true, (107437/500000)⟩⟩, ⟨.polynomial 120, [12, 72, 43, 34, 79, 50, 33], ⟨256, true, (274313/1000000)⟩⟩, ⟨.polynomial 23, [49, 67, 78, 10, 84, 81, 56], ⟨27, true, (22051/100000)⟩⟩, ⟨.polynomial 27, [65, 77, 71, 22, 4, 68, 56], ⟨357, true, (109937/500000)⟩⟩]
def state107 : List Endpoint := [⟨357, true, (109937/500000)⟩, ⟨27, true, (22051/100000)⟩, ⟨256, true, (274313/1000000)⟩, ⟨26, true, (107437/500000)⟩, ⟨479, true, (133037/1000000)⟩, ⟨359, true, (50899/250000)⟩, ⟨168, true, (114541/1000000)⟩, ⟨48, true, (226059/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨357, true, (109937/500000)⟩, ⟨27, true, (22051/100000)⟩, ⟨256, true, (274313/1000000)⟩, ⟨26, true, (107437/500000)⟩, ⟨479, true, (133037/1000000)⟩, ⟨168, true, (114541/1000000)⟩, ⟨48, true, (226059/1000000)⟩, ⟨689, true, (200143/1000000)⟩, ⟨568, true, (89593/500000)⟩, ⟨167, true, (146677/1000000)⟩, ⟨137, true, (254251/1000000)⟩, ⟨13, true, (136387/1000000)⟩, ⟨47, true, (154049/1000000)⟩, ⟨236, true, (140841/1000000)⟩, ⟨239, true, (453153/1000000)⟩, ⟨36, true, (83041/500000)⟩, ⟨169, true, (374737/1000000)⟩, ⟨139, true, (241169/500000)⟩, ⟨135, true, (284659/500000)⟩, ⟨349, true, (419479/1000000)⟩, ⟨347, true, (91053/250000)⟩, ⟨234, true, (326257/1000000)⟩, ⟨457, true, (40727/250000)⟩, ⟨347, false, (13977/31250)⟩, ⟨237, true, (87773/250000)⟩, ⟨146, false, (360167/1000000)⟩, ⟨126, true, (159429/500000)⟩, ⟨467, true, (44553/250000)⟩, ⟨179, true, (8443/62500)⟩, ⟨469, true, (233479/1000000)⟩, ⟨456, true, (47873/250000)⟩, ⟨134, false, (649103/1000000)⟩, ⟨123, true, (65213/200000)⟩, ⟨125, true, (48081/125000)⟩, ⟨39, false, (8989400932081/11000000000000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨25, false, (332832270073/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537819/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 21, 24, 25, 26, 27, 29, 34, 36, 37, 39, 40, 41, 42, 44, 46, 47, 48, 49, 61, 62, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 121, [18, 50, 33, 46, 32, 30, 25], ⟨235, true, (419687/1000000)⟩⟩, ⟨.polynomial 109, [12, 38, 18, 55, 54, 1, 35], ⟨157, true, (95433/1000000)⟩⟩, ⟨.polynomial 122, [23, 11, 53, 46, 34, 29, 33], ⟨267, true, (240301/1000000)⟩⟩, ⟨.polynomial 34, [24, 19, 54, 45, 35, 32, 34], ⟨269, true, (95673/250000)⟩⟩, ⟨.polynomial 37, [7, 56, 51], ⟨28, true, (200437/500000)⟩⟩, ⟨.polynomial 39, [20, 57, 48], ⟨38, true, (176041/500000)⟩⟩, ⟨.polynomial 104, [19, 56, 52], ⟨234, true, (326841/1000000)⟩⟩, ⟨.polynomial 105, [9, 54, 15], ⟨258, true, (546499/1000000)⟩⟩]
def state108 : List Endpoint := [⟨258, true, (546499/1000000)⟩, ⟨234, true, (326841/1000000)⟩, ⟨38, true, (176041/500000)⟩, ⟨28, true, (200437/500000)⟩, ⟨269, true, (95673/250000)⟩, ⟨267, true, (240301/1000000)⟩, ⟨157, true, (95433/1000000)⟩, ⟨235, true, (419687/1000000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 118, [34, 55, 13], ⟨128, true, (526399/1000000)⟩⟩, ⟨.polynomial 45, [56, 5, 16], ⟨289, true, (135167/200000)⟩⟩, ⟨.polynomial 46, [20, 51, 38], ⟨139, true, (482339/1000000)⟩⟩, ⟨.polynomial 47, [54, 53, 18], ⟨389, true, (386143/1000000)⟩⟩, ⟨.polynomial 48, [34, 51, 10], ⟨145, true, (351341/1000000)⟩⟩, ⟨.polynomial 85, [52, 17, 41], ⟨149, true, (2889/8000)⟩⟩, ⟨.polynomial 53, [1], ⟨134, false, (648659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 63, 69, 16, 21, 64, 55], ⟨478, true, (5503/40000)⟩⟩]
def state109 : List Endpoint := [⟨478, true, (5503/40000)⟩, ⟨134, false, (648659/1000000)⟩, ⟨149, true, (2889/8000)⟩, ⟨145, true, (351341/1000000)⟩, ⟨389, true, (386143/1000000)⟩, ⟨139, true, (482339/1000000)⟩, ⟨289, true, (135167/200000)⟩, ⟨128, true, (526399/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨478, true, (5503/40000)⟩, ⟨134, false, (648659/1000000)⟩, ⟨149, true, (2889/8000)⟩, ⟨389, true, (386143/1000000)⟩, ⟨139, true, (482339/1000000)⟩, ⟨289, true, (135167/200000)⟩, ⟨128, true, (526399/1000000)⟩, ⟨258, true, (546499/1000000)⟩, ⟨234, true, (326841/1000000)⟩, ⟨38, true, (176041/500000)⟩, ⟨28, true, (200437/500000)⟩, ⟨269, true, (95673/250000)⟩, ⟨267, true, (240301/1000000)⟩, ⟨157, true, (95433/1000000)⟩, ⟨235, true, (419687/1000000)⟩, ⟨26, true, (107437/500000)⟩, ⟨47, true, (154049/1000000)⟩, ⟨239, true, (453153/1000000)⟩, ⟨36, true, (83041/500000)⟩, ⟨349, true, (419479/1000000)⟩, ⟨347, true, (91053/250000)⟩, ⟨347, false, (13977/31250)⟩, ⟨237, true, (87773/250000)⟩, ⟨38, false, (137887729543/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 28, 30, 31, 35, 36, 39, 40, 51, 53, 54, 55, 56, 59, 60, 61, 62, 65, 66, 68, 69, 70, 71] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [23, 28, 34, 18, 16, 20, 0], ⟨467, true, (178567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [22, 0, 30, 32, 9, 23], ⟨236, true, (140963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [23, 1, 31, 33, 23], ⟨346, false, (175697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [24, 2, 32, 34, 4, 29], ⟨146, false, (359569/1000000)⟩⟩]
def state110 : List Endpoint := [⟨146, false, (359569/1000000)⟩, ⟨346, false, (175697/1000000)⟩, ⟨236, true, (140963/1000000)⟩, ⟨467, true, (178567/1000000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-200437/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-176041/500000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-326841/1000000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-419687/1000000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-453153/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-546499/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-135167/200000),[])]
def factor10 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-526399/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-419479/1000000),[])]
def factor13 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((648659/1000000),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-2889/8000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-140963/1000000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((175697/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-91053/250000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-95433/1000000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-240301/1000000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-95673/250000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation37
def factor37 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation38
def terms : SignedPoly := earSupportTerms (1,0,2,6,4) true (115197289/100000000)
end CoordinateRelation38
def factor38 : Polynomial := [((-79240389/100000000),[5]), ((79240389/100000000),[0]), ((115197289/100000000),[5, 6]), ((-115197289/100000000),[0, 6])]
def factor39 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-386143/1000000),[])]
def factor40 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-482339/1000000),[])]
def factor41 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (200437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((200437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (176041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((176041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨234, true, (326841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((326841/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (419687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((419687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (453153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((453153/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (546499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((546499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (135167/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((135167/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (526399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((526399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (419479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((419479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (648659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((648659/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (2889/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((2889/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (140963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((140963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (175697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((175697/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (91053/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((91053/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (95433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((95433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (240301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((240301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (95673/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((95673/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation37.terms (by simpa [CoordinateRelation37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 6 4 true (3049/10000) (927/2000) (3049/10000) (115197289/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,6) true (927/2000) (107437/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨26, true, (107437/500000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨246, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (359569/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((359569/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨389, true, (386143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((386143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (482339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((482339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((373937/1000000),(123287/250000)), ((233387/1000000),(333013/1000000)), ((345669/500000),(7919/10000)), ((630741/1000000),(129493/200000)), ((537819/1000000),(407003/500000)), ((130641/200000),(179211/250000)), ((343933/500000),(412651/500000)), ((10329/50000),(83699/200000)), ((147439/500000),(541421/1000000)), ((79027/125000),(170399/200000)), ((937031/1000000),1), ((266803/1000000),(87441/250000)), ((317989/1000000),(93963/200000)), ((900343/1000000),1)]

def box0 : Box := [((305973/1000000),(567583/1000000)), ((42521/250000),(203563/500000)), ((623237/1000000),(860279/1000000)), ((537819/1000000),(395501/500000)), ((266971/500000),(860279/1000000)), ((537819/1000000),(21319/25000)), ((415893/1000000),(422607/500000)), ((131649/1000000),(249491/500000)), ((139837/500000),(585399/1000000)), ((623389/1000000),(109331/125000)), ((361177/500000),1), ((40181/250000),(107463/200000)), ((42521/250000),(31657/55000)), ((430489/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(305973/1000000)⟩, ⟨1,1,true,(42521/250000)⟩, ⟨2,11,true,(40181/250000)⟩, ⟨3,12,true,(42521/250000)⟩, ⟨4,2,true,(291641/500000)⟩, ⟨5,2,true,(589771/1000000)⟩, ⟨6,1,false,(203563/500000)⟩, ⟨6,2,true,(623237/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((305973/1000000),(567583/1000000)), ((42521/250000),(203563/500000)), ((623237/1000000),(852447/1000000)), ((537819/1000000),(356851/500000)), ((266971/500000),(860279/1000000)), ((541067/1000000),(12069/15625)), ((415893/1000000),(422607/500000)), ((131649/1000000),(249491/500000)), ((139837/500000),(585399/1000000)), ((623389/1000000),(109331/125000)), ((845919/1000000),1), ((40181/250000),(56853/125000)), ((42521/250000),(113847/200000)), ((430489/500000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(56853/125000)⟩, ⟨8,10,true,(775063/1000000)⟩, ⟨9,10,true,(845919/1000000)⟩, ⟨10,5,true,(541067/1000000)⟩, ⟨11,2,false,(852447/1000000)⟩, ⟨12,12,false,(113847/200000)⟩, ⟨13,3,false,(356851/500000)⟩, ⟨14,5,false,(12069/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((305973/1000000),(567583/1000000)), ((42521/250000),(203563/500000)), ((623237/1000000),(852447/1000000)), ((537819/1000000),(356851/500000)), ((266971/500000),(860279/1000000)), ((541067/1000000),(12069/15625)), ((44127/100000),(412651/500000)), ((10329/50000),(249491/500000)), ((139837/500000),(142423/250000)), ((623389/1000000),(170399/200000)), ((845919/1000000),1), ((40181/250000),(56853/125000)), ((42521/250000),(113847/200000)), ((900343/1000000),1)]
def cutGroup2 : List Cut := [⟨14,13,true,(900343/1000000)⟩, ⟨15,7,true,(10329/50000)⟩, ⟨16,6,false,(41591/50000)⟩, ⟨17,6,false,(412651/500000)⟩, ⟨18,6,true,(44127/100000)⟩, ⟨19,9,false,(108157/125000)⟩, ⟨20,8,false,(142423/250000)⟩, ⟨21,9,false,(170399/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((305973/1000000),(567583/1000000)), ((42521/250000),(203563/500000)), ((623237/1000000),(852447/1000000)), ((537819/1000000),(356851/500000)), ((266971/500000),(852447/1000000)), ((541067/1000000),(12069/15625)), ((69097/125000),(412651/500000)), ((10329/50000),(83699/200000)), ((147439/500000),(142423/250000)), ((79027/125000),(170399/200000)), ((845919/1000000),1), ((40181/250000),(56853/125000)), ((42521/250000),(113847/200000)), ((900343/1000000),1)]
def cutGroup3 : List Cut := [⟨22,6,true,(4787/10000)⟩, ⟨23,6,true,(497421/1000000)⟩, ⟨24,9,true,(79027/125000)⟩, ⟨25,8,true,(147439/500000)⟩, ⟨26,7,false,(83699/200000)⟩, ⟨27,6,true,(8447/15625)⟩, ⟨28,6,true,(69097/125000)⟩, ⟨29,4,false,(852447/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((305973/1000000),(271993/500000)), ((199381/1000000),(333013/1000000)), ((623237/1000000),(41591/50000)), ((297289/500000),(356851/500000)), ((537819/1000000),(41591/50000)), ((541067/1000000),(12069/15625)), ((69097/125000),(412651/500000)), ((10329/50000),(83699/200000)), ((147439/500000),(142423/250000)), ((79027/125000),(170399/200000)), ((845919/1000000),1), ((40181/250000),(56853/125000)), ((199381/1000000),(113847/200000)), ((900343/1000000),1)]
def cutGroup4 : List Cut := [⟨30,2,false,(41591/50000)⟩, ⟨31,4,false,(41591/50000)⟩, ⟨32,12,true,(199381/1000000)⟩, ⟨33,0,false,(271993/500000)⟩, ⟨33,1,true,(199381/1000000)⟩, ⟨34,4,true,(537819/1000000)⟩, ⟨35,1,false,(333013/1000000)⟩, ⟨35,3,true,(297289/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((373937/1000000),(123287/250000)), ((233387/1000000),(333013/1000000)), ((623237/1000000),(41591/50000)), ((297289/500000),(356851/500000)), ((537819/1000000),(41591/50000)), ((130641/200000),(12069/15625)), ((343933/500000),(412651/500000)), ((10329/50000),(83699/200000)), ((147439/500000),(541421/1000000)), ((79027/125000),(170399/200000)), ((13537/15625),1), ((40181/250000),(56853/125000)), ((199381/1000000),(113847/200000)), ((900343/1000000),1)]
def cutGroup5 : List Cut := [⟨35,10,true,(13537/15625)⟩, ⟨36,8,false,(541421/1000000)⟩, ⟨37,5,true,(297289/500000)⟩, ⟨38,6,true,(343933/500000)⟩, ⟨0,0,true,(373937/1000000)⟩, ⟨1,0,false,(123287/250000)⟩, ⟨1,1,true,(233387/1000000)⟩, ⟨1,5,true,(130641/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((373937/1000000),(123287/250000)), ((233387/1000000),(333013/1000000)), ((345669/500000),(7919/10000)), ((630741/1000000),(356851/500000)), ((537819/1000000),(41591/50000)), ((130641/200000),(12069/15625)), ((343933/500000),(412651/500000)), ((10329/50000),(83699/200000)), ((147439/500000),(541421/1000000)), ((79027/125000),(170399/200000)), ((937031/1000000),1), ((266803/1000000),(87441/250000)), ((233387/1000000),(113847/200000)), ((900343/1000000),1)]
def cutGroup6 : List Cut := [⟨2,11,true,(266803/1000000)⟩, ⟨3,12,true,(233387/1000000)⟩, ⟨4,2,true,(345669/500000)⟩, ⟨7,3,true,(630741/1000000)⟩, ⟨7,10,true,(910889/1000000)⟩, ⟨7,11,false,(87441/250000)⟩, ⟨11,2,false,(7919/10000)⟩, ⟨11,10,true,(937031/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨39,12,false,(93963/200000)⟩, ⟨13,3,false,(129493/200000)⟩, ⟨13,5,false,(179211/250000)⟩, ⟨40,12,true,(317989/1000000)⟩, ⟨41,4,false,(407003/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor14.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor14 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  exact coordinate_false p hbox hs hstate110


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmpmpm
