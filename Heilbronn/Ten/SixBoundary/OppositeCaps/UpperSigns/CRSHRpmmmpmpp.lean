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

/-! The scalar contradiction of the CR/SH route Rpmmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmpmpp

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

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (387476197/1575025000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (387476197/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-387476197/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 2 3 6 8
def clause : Clause := [[(-1,[236, 48]), (-1,[368, 24]), (-1,[268, 34]), (1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (-1,[268, 347]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 9 2 3 6 8
def clause : Clause := [[(-1,[236, 489]), (-1,[368, 249]), (-1,[268, 349]), (1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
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
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 7 2 4 6 8
def clause : Clause := [[(1,[246, 378]), (-1,[468, 237]), (-1,[268, 347]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(1,[234, 678]), (-1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,1,6,8⟩
def clause : Clause := [[(-1,[124, 468]), (-1,[246, 148]), (1,[248, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (0,1,7,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 9 0 2 3 5
def clause : Clause := [[(1,[23, 159]), (-1,[235, 19]), (1,[35, 129]), (-1,[25, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 2 3 1 9
def clause : Clause := [[(-1,[123, 689]), (-1,[139, 268]), (-1,[129, 368]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    signed_clause hs C85.terms (by
      have h := p.upper_area.2
      norm_num [C85.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,7,6,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 57, 76, 60, 19], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [80, 46, 75, 59, 17], ⟨235, true, (220753/1000000)⟩⟩, ⟨.polynomial 2, [81, 40, 73, 60, 18], ⟨239, true, (90159/500000)⟩⟩, ⟨.polynomial 3, [63, 37, 60, 52, 7], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 4, [55, 40, 52, 41, 9], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [81, 38, 67, 62, 11], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [65, 74, 47, 84, 59, 81, 15], ⟨46, true, (1143/10000)⟩⟩, ⟨.polynomial 7, [64, 73, 41, 84, 3, 74, 21], ⟨127, true, (117007/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (117007/1000000)⟩, ⟨46, true, (1143/10000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨239, true, (90159/500000)⟩, ⟨235, true, (220753/1000000)⟩, ⟨123, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 74, 42, 82, 57, 75, 22], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 9, [46, 48, 35, 58, 44, 0, 9], ⟨357, true, (717/6250)⟩⟩, ⟨.polynomial 10, [87, 44, 64, 4, 76, 67, 11], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 11, [85, 45, 1, 5, 77, 62, 12], ⟨37, true, (39951/250000)⟩⟩, ⟨.polynomial 12, [70, 45, 50, 69, 9, 7, 16], ⟨289, true, (247289/1000000)⟩⟩, ⟨.polynomial 13, [72, 44, 54, 9, 66, 62, 22], ⟨467, true, (28791/250000)⟩⟩, ⟨.polynomial 14, [73, 43, 55, 69, 67, 61, 23], ⟨469, true, (33153/250000)⟩⟩, ⟨.polynomial 15, [94, 40, 89, 68, 92, 56, 25], ⟨68, true, (98363/1000000)⟩⟩]
def state1 : List Endpoint := [⟨68, true, (98363/1000000)⟩, ⟨469, true, (33153/250000)⟩, ⟨467, true, (28791/250000)⟩, ⟨289, true, (247289/1000000)⟩, ⟨37, true, (39951/250000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨357, true, (717/6250)⟩, ⟨137, true, (38003/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 69, 73, 57, 15, 48, 27], ⟨168, true, (13297/100000)⟩⟩, ⟨.polynomial 17, [69, 0, 54, 58, 63, 49, 21], ⟨568, true, (23343/250000)⟩⟩, ⟨.polynomial 18, [51, 59, 61, 50, 65, 1, 22], ⟨689, true, (25383/250000)⟩⟩, ⟨.polynomial 19, [8, 85, 73], ⟨25, true, (318019/1000000)⟩⟩, ⟨.polynomial 20, [92, 13, 70], ⟨34, true, (3003/10000)⟩⟩, ⟨.polynomial 21, [75, 13, 49], ⟨125, true, (303007/1000000)⟩⟩, ⟨.polynomial 22, [72, 64, 8], ⟨347, true, (75291/250000)⟩⟩, ⟨.polynomial 23, [73, 63, 8], ⟨349, true, (79653/250000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (79653/250000)⟩, ⟨347, true, (75291/250000)⟩, ⟨125, true, (303007/1000000)⟩, ⟨34, true, (3003/10000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨689, true, (25383/250000)⟩, ⟨568, true, (23343/250000)⟩, ⟨168, true, (13297/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 63, 45], ⟨139, true, (84503/250000)⟩⟩, ⟨.polynomial 25, [66, 65, 6], ⟨389, true, (71883/250000)⟩⟩, ⟨.polynomial 26, [3, 31], ⟨357, true, (32929/250000)⟩⟩, ⟨.polynomial 27, [87], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 28, [65], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 29, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 30, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 31, [], ⟨458, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (32929/250000)⟩, ⟨389, true, (71883/250000)⟩, ⟨139, true, (84503/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 33, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [51, 7, 100, 22, 53, 94, 41], ⟨247, false, (117437/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [52, 8, 101, 23, 51, 38], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 9, 102, 24, 98, 11, 62], ⟨179, true, (29749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [53, 78, 21, 109, 107, 89, 73], ⟨456, true, (64133/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 88, 94, 97, 114, 111, 32], ⟨16, true, (9591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,3, true⟩, [48, 80, 92, 98, 118, 55], ⟨36, false, (308611/1000000)⟩⟩]
def state4 : List Endpoint := [⟨36, false, (308611/1000000)⟩, ⟨16, true, (9591/100000)⟩, ⟨456, true, (64133/500000)⟩, ⟨179, true, (29749/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (117437/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [49, 81, 93, 99, 118, 19, 108], ⟨46, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [50, 82, 94, 100, 21, 115, 106], ⟨56, true, (19911/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [51, 83, 95, 101, 99, 93, 37], ⟨146, true, (247021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [52, 84, 96, 102, 39, 20, 74], ⟨467, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [53, 85, 97, 103, 99, 20, 73], ⟨469, true, (34849/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [54, 86, 98, 104, 23, 91, 72], ⟨156, true, (63071/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [55, 87, 99, 105, 38, 37, 68], ⟨167, true, (55407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [56, 88, 100, 106, 34, 21], ⟨689, true, (114761/1000000)⟩⟩]
def state5 : List Endpoint := [⟨689, true, (114761/1000000)⟩, ⟨167, true, (55407/500000)⟩, ⟨156, true, (63071/200000)⟩, ⟨469, true, (34849/200000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨56, true, (19911/62500)⟩, ⟨46, true, (76001/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨689, true, (114761/1000000)⟩, ⟨167, true, (55407/500000)⟩, ⟨156, true, (63071/200000)⟩, ⟨469, true, (34849/200000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨56, true, (19911/62500)⟩, ⟨46, true, (76001/500000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨16, true, (9591/100000)⟩, ⟨456, true, (64133/500000)⟩, ⟨179, true, (29749/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (117437/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨34, true, (3003/10000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨568, true, (23343/250000)⟩, ⟨168, true, (13297/100000)⟩, ⟨137, true, (38003/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨235, true, (220753/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 30, 31, 39, 43, 46, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 87, 88, 89, 90, 92, 94, 96, 98, 100, 101, 102, 105, 106, 108, 109, 110, 111, 112, 114, 115, 117, 120, 121, 122, 124, 126, 127] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [19, 5, 64, 67, 41, 39, 75], ⟨69, false, (719071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [20, 6, 65, 68, 31, 29], ⟨169, false, (586241/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [32, 13, 62, 27, 70, 61, 59], ⟨457, true, (12333/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [32, 55, 59, 0, 88, 25, 87], ⟨27, true, (140291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 56, 60, 1, 25, 87, 86], ⟨37, true, (180043/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 57, 61, 2, 12, 11, 14], ⟨67, true, (2819/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [35, 58, 62, 3, 79, 33, 26], ⟨237, true, (60661/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [36, 59, 63, 4, 38, 26], ⟨347, false, (36313/62500)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (36313/62500)⟩, ⟨237, true, (60661/250000)⟩, ⟨67, true, (2819/20000)⟩, ⟨37, true, (180043/1000000)⟩, ⟨27, true, (140291/1000000)⟩, ⟨457, true, (12333/100000)⟩, ⟨169, false, (586241/1000000)⟩, ⟨69, false, (719071/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [36, 19, 62, 64, 63, 32, 8], ⟨678, true, (51487/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 55, 20, 10, 68, 19, 66], ⟨457, true, (2026/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [8, 56, 21, 11, 36, 65, 63], ⟨478, true, (24069/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 57, 22, 12, 62, 34, 59], ⟨578, true, (61291/500000)⟩⟩, ⟨.polynomial 34, [34, 52], ⟨24, true, (161223/1000000)⟩⟩, ⟨.polynomial 35, [9, 91, 83], ⟨25, true, (326291/1000000)⟩⟩, ⟨.polynomial 36, [95, 21, 81], ⟨34, true, (169001/500000)⟩⟩, ⟨.polynomial 37, [10, 89, 75], ⟨39, true, (366043/1000000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (366043/1000000)⟩, ⟨34, true, (169001/500000)⟩, ⟨25, true, (326291/1000000)⟩, ⟨24, true, (161223/1000000)⟩, ⟨578, true, (61291/500000)⟩, ⟨478, true, (24069/250000)⟩, ⟨457, true, (2026/15625)⟩, ⟨678, true, (51487/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [96, 94, 6], ⟨45, true, (19729/62500)⟩⟩, ⟨.polynomial 39, [84, 81, 22], ⟨134, true, (433021/1000000)⟩⟩, ⟨.polynomial 40, [85, 81, 22], ⟨347, true, (339053/1000000)⟩⟩, ⟨.polynomial 41, [86, 80, 22], ⟨349, true, (72049/200000)⟩⟩, ⟨.polynomial 42, [45, 80, 31], ⟨139, true, (45501/125000)⟩⟩, ⟨.polynomial 43, [84, 83, 12], ⟨378, true, (144487/500000)⟩⟩, ⟨.polynomial 44, [12, 78, 74], ⟨145, true, (19729/62500)⟩⟩, ⟨.polynomial 45, [79, 77, 34], ⟨149, true, (76249/250000)⟩⟩]
def state8 : List Endpoint := [⟨149, true, (76249/250000)⟩, ⟨145, true, (19729/62500)⟩, ⟨378, true, (144487/500000)⟩, ⟨139, true, (45501/125000)⟩, ⟨349, true, (72049/200000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨134, true, (433021/1000000)⟩, ⟨45, true, (19729/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [76, 12, 71], ⟨158, true, (154291/500000)⟩⟩, ⟨.polynomial 47, [98, 4, 45, 5, 44], ⟨239, true, (140129/500000)⟩⟩, ⟨.polynomial 48, [19, 88, 98, 89, 38], ⟨236, true, (94289/1000000)⟩⟩, ⟨.polynomial 49, [12, 85, 10, 93, 58], ⟨48, true, (6601/62500)⟩⟩, ⟨.polynomial 3, [101, 84, 99, 9, 47], ⟨247, true, (235571/1000000)⟩⟩, ⟨.polynomial 50, [102, 55, 100, 95, 48], ⟨248, true, (24681/250000)⟩⟩, ⟨.polynomial 51, [103, 6, 101, 10, 49], ⟨249, true, (330081/1000000)⟩⟩, ⟨.polynomial 4, [13, 89, 97, 8, 62], ⟨148, true, (120969/1000000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (120969/1000000)⟩, ⟨249, true, (330081/1000000)⟩, ⟨248, true, (24681/250000)⟩, ⟨247, true, (235571/1000000)⟩, ⟨48, true, (6601/62500)⟩, ⟨236, true, (94289/1000000)⟩, ⟨239, true, (140129/500000)⟩, ⟨158, true, (154291/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [116, 8, 107, 103, 64], ⟨14, true, (23571/200000)⟩⟩, ⟨.polynomial 7, [104, 111, 89, 19, 4, 112, 73], ⟨127, true, (132933/1000000)⟩⟩, ⟨.polynomial 8, [16, 112, 90, 117, 15, 113, 74], ⟨137, true, (80633/500000)⟩⟩, ⟨.polynomial 52, [16, 112, 95, 18, 15, 113, 78], ⟨479, true, (26923/250000)⟩⟩, ⟨.polynomial 53, [38, 102, 60, 104, 11, 103, 55], ⟨568, true, (103257/1000000)⟩⟩, ⟨.polynomial 54, [108, 100, 93, 10, 3, 104, 50], ⟨136, true, (12901/125000)⟩⟩, ⟨.polynomial 55, [93, 31, 107, 19, 8, 101, 50], ⟨246, true, (122989/1000000)⟩⟩, ⟨.polynomial 56, [6, 99, 95, 23, 115, 19, 69], ⟨47, true, (4551/40000)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (4551/40000)⟩, ⟨246, true, (122989/1000000)⟩, ⟨136, true, (12901/125000)⟩, ⟨568, true, (103257/1000000)⟩, ⟨479, true, (26923/250000)⟩, ⟨137, true, (80633/500000)⟩, ⟨127, true, (132933/1000000)⟩, ⟨14, true, (23571/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨47, true, (4551/40000)⟩, ⟨246, true, (122989/1000000)⟩, ⟨136, true, (12901/125000)⟩, ⟨568, true, (103257/1000000)⟩, ⟨479, true, (26923/250000)⟩, ⟨137, true, (80633/500000)⟩, ⟨127, true, (132933/1000000)⟩, ⟨14, true, (23571/200000)⟩, ⟨148, true, (120969/1000000)⟩, ⟨249, true, (330081/1000000)⟩, ⟨247, true, (235571/1000000)⟩, ⟨48, true, (6601/62500)⟩, ⟨236, true, (94289/1000000)⟩, ⟨239, true, (140129/500000)⟩, ⟨158, true, (154291/500000)⟩, ⟨145, true, (19729/62500)⟩, ⟨378, true, (144487/500000)⟩, ⟨349, true, (72049/200000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨134, true, (433021/1000000)⟩, ⟨34, true, (169001/500000)⟩, ⟨25, true, (326291/1000000)⟩, ⟨24, true, (161223/1000000)⟩, ⟨478, true, (24069/250000)⟩, ⟨457, true, (2026/15625)⟩, ⟨347, false, (36313/62500)⟩, ⟨237, true, (60661/250000)⟩, ⟨67, true, (2819/20000)⟩, ⟨69, false, (719071/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨179, true, (29749/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25, 26, 27, 29, 30, 32, 33, 34, 39, 45, 48, 51, 52, 54, 55, 56, 57, 58, 59, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 121, 123, 124, 126] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [21, 66, 78, 7, 85, 79, 41], ⟨27, true, (70169/500000)⟩⟩, ⟨.polynomial 57, [27, 9, 17, 80, 81, 67, 39], ⟨278, true, (246803/1000000)⟩⟩, ⟨.polynomial 15, [92, 5, 90, 79, 23, 73, 50], ⟨68, true, (105471/1000000)⟩⟩, ⟨.polynomial 16, [22, 80, 82, 74, 42, 68, 52], ⟨168, true, (160137/1000000)⟩⟩, ⟨.polynomial 58, [22, 81, 14, 75, 30, 69, 53], ⟨678, true, (57581/500000)⟩⟩, ⟨.polynomial 17, [81, 1, 20, 76, 78, 70, 43], ⟨568, true, (30723/250000)⟩⟩, ⟨.polynomial 59, [43, 95, 45], ⟨13, true, (123/1000)⟩⟩, ⟨.polynomial 19, [6, 92, 85], ⟨25, true, (163169/500000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (163169/500000)⟩, ⟨13, true, (123/1000)⟩, ⟨568, true, (30723/250000)⟩, ⟨678, true, (57581/500000)⟩, ⟨168, true, (160137/1000000)⟩, ⟨68, true, (105471/1000000)⟩, ⟨278, true, (246803/1000000)⟩, ⟨27, true, (70169/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [8, 93, 32], ⟨45, true, (336439/1000000)⟩⟩, ⟨.polynomial 61, [21, 10, 84], ⟨234, true, (155139/500000)⟩⟩, ⟨.polynomial 62, [22, 87, 81], ⟨238, true, (280289/1000000)⟩⟩, ⟨.polynomial 63, [86, 13, 40], ⟨134, true, (443229/1000000)⟩⟩, ⟨.polynomial 64, [14, 83, 8], ⟨138, true, (71269/200000)⟩⟩, ⟨.polynomial 65, [85, 84, 8], ⟨378, true, (150581/500000)⟩⟩, ⟨.polynomial 66, [80, 18, 45], ⟨149, true, (39961/125000)⟩⟩, ⟨.polynomial 67, [41, 52], ⟨37, true, (5737/31250)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (5737/31250)⟩, ⟨149, true, (39961/125000)⟩, ⟨378, true, (150581/500000)⟩, ⟨138, true, (71269/200000)⟩, ⟨134, true, (443229/1000000)⟩, ⟨238, true, (280289/1000000)⟩, ⟨234, true, (155139/500000)⟩, ⟨45, true, (336439/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [34, 59], ⟨357, true, (148287/1000000)⟩⟩, ⟨.polynomial 27, [7], ⟨123, true, (155139/500000)⟩⟩, ⟨.polynomial 28, [33], ⟨134, false, (42771/62500)⟩⟩, ⟨.polynomial 28, [7], ⟨145, false, (556771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [75, 3, 105, 4, 77, 10, 65], ⟨247, false, (291933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [75, 92, 18, 108, 12, 97, 89], ⟨456, true, (137923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [74, 46, 107, 22, 104, 7, 84], ⟨179, true, (123553/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [51, 81, 104, 50, 14, 1, 90], ⟨457, true, (65147/500000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (65147/500000)⟩, ⟨179, true, (123553/1000000)⟩, ⟨456, true, (137923/1000000)⟩, ⟨247, false, (291933/500000)⟩, ⟨145, false, (556771/1000000)⟩, ⟨134, false, (42771/62500)⟩, ⟨123, true, (155139/500000)⟩, ⟨357, true, (148287/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [71, 95, 101, 36, 46, 44, 35], ⟨46, true, (167413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [72, 96, 102, 37, 104, 13, 33], ⟨146, true, (255233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [73, 97, 103, 38, 36, 44, 49], ⟨467, true, (8913/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [74, 98, 104, 39, 36, 44, 91], ⟨469, true, (201217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [75, 99, 105, 40, 34, 33, 87], ⟨167, true, (116217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [76, 100, 106, 41, 27, 15], ⟨678, true, (117581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 4, 32, 105, 72, 70], ⟨169, false, (23159/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [56, 4, 103, 106, 12, 97], ⟨146, false, (112593/250000)⟩⟩]
def state14 : List Endpoint := [⟨146, false, (112593/250000)⟩, ⟨169, false, (23159/40000)⟩, ⟨678, true, (117581/1000000)⟩, ⟨167, true, (116217/1000000)⟩, ⟨469, true, (201217/1000000)⟩, ⟨467, true, (8913/50000)⟩, ⟨146, true, (255233/1000000)⟩, ⟨46, true, (167413/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨146, false, (112593/250000)⟩, ⟨169, false, (23159/40000)⟩, ⟨678, true, (117581/1000000)⟩, ⟨167, true, (116217/1000000)⟩, ⟨469, true, (201217/1000000)⟩, ⟨467, true, (8913/50000)⟩, ⟨146, true, (255233/1000000)⟩, ⟨46, true, (167413/1000000)⟩, ⟨457, true, (65147/500000)⟩, ⟨179, true, (123553/1000000)⟩, ⟨456, true, (137923/1000000)⟩, ⟨247, false, (291933/500000)⟩, ⟨145, false, (556771/1000000)⟩, ⟨134, false, (42771/62500)⟩, ⟨123, true, (155139/500000)⟩, ⟨357, true, (148287/1000000)⟩, ⟨138, true, (71269/200000)⟩, ⟨238, true, (280289/1000000)⟩, ⟨234, true, (155139/500000)⟩, ⟨25, true, (163169/500000)⟩, ⟨13, true, (123/1000)⟩, ⟨568, true, (30723/250000)⟩, ⟨47, true, (4551/40000)⟩, ⟨246, true, (122989/1000000)⟩, ⟨136, true, (12901/125000)⟩, ⟨479, true, (26923/250000)⟩, ⟨137, true, (80633/500000)⟩, ⟨148, true, (120969/1000000)⟩, ⟨239, true, (140129/500000)⟩, ⟨158, true, (154291/500000)⟩, ⟨145, true, (19729/62500)⟩, ⟨34, true, (169001/500000)⟩, ⟨24, true, (161223/1000000)⟩, ⟨237, true, (60661/250000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 24, 25, 26, 32, 33, 34, 36, 37, 40, 45, 46, 47, 52, 54, 58, 62, 64, 65, 66, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [35, 2, 71, 72, 33, 17], ⟨236, true, (47261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [13, 64, 67, 9, 33, 20, 89], ⟨27, true, (143371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 65, 68, 10, 33, 89, 22], ⟨37, true, (10463/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 66, 69, 11, 46, 16], ⟨347, false, (551863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [45, 13, 29, 70, 22, 18, 32], ⟨237, true, (146159/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 63, 14, 8, 35, 15, 72], ⟨457, true, (8647/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 64, 15, 9, 35, 27, 66], ⟨578, true, (134007/1000000)⟩⟩, ⟨.polynomial 35, [5, 91, 85], ⟨25, true, (329371/1000000)⟩⟩]
def state15 : List Endpoint := [⟨25, true, (329371/1000000)⟩, ⟨578, true, (134007/1000000)⟩, ⟨457, true, (8647/62500)⟩, ⟨237, true, (146159/500000)⟩, ⟨347, false, (551863/1000000)⟩, ⟨37, true, (10463/50000)⟩, ⟨27, true, (143371/1000000)⟩, ⟨236, true, (47261/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [94, 15, 83], ⟨34, true, (353413/1000000)⟩⟩, ⟨.polynomial 68, [6, 93, 24], ⟨35, true, (450547/1000000)⟩⟩, ⟨.polynomial 37, [7, 90, 79], ⟨39, true, (19763/50000)⟩⟩, ⟨.polynomial 38, [33, 95, 5], ⟨45, true, (345127/1000000)⟩⟩, ⟨.polynomial 69, [11, 35, 87], ⟨234, true, (310511/1000000)⟩⟩, ⟨.polynomial 70, [12, 90, 84], ⟨238, true, (140261/500000)⟩⟩, ⟨.polynomial 39, [89, 38, 20], ⟨134, true, (451441/1000000)⟩⟩, ⟨.polynomial 40, [90, 87, 20], ⟨347, true, (18213/50000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (18213/50000)⟩, ⟨134, true, (451441/1000000)⟩, ⟨238, true, (140261/500000)⟩, ⟨234, true, (310511/1000000)⟩, ⟨45, true, (345127/1000000)⟩, ⟨39, true, (19763/50000)⟩, ⟨35, true, (450547/1000000)⟩, ⟨34, true, (353413/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [91, 86, 20], ⟨349, true, (387217/1000000)⟩⟩, ⟨.polynomial 42, [43, 86, 26], ⟨139, true, (377819/1000000)⟩⟩, ⟨.polynomial 44, [12, 84, 81], ⟨145, true, (5068/15625)⟩⟩, ⟨.polynomial 45, [85, 44, 28], ⟨149, true, (64849/200000)⟩⟩, ⟨.polynomial 46, [83, 13, 79], ⟨158, true, (320007/1000000)⟩⟩, ⟨.polynomial 71, [110, 9, 13, 12, 76], ⟨24, true, (6777/40000)⟩⟩, ⟨.polynomial 72, [13, 94, 19, 97, 18], ⟨36, true, (94821/1000000)⟩⟩, ⟨.polynomial 47, [10, 5, 37, 6, 36], ⟨239, true, (86749/250000)⟩⟩]
def state17 : List Endpoint := [⟨239, true, (86749/250000)⟩, ⟨36, true, (94821/1000000)⟩, ⟨24, true, (6777/40000)⟩, ⟨158, true, (320007/1000000)⟩, ⟨149, true, (64849/200000)⟩, ⟨145, true, (5068/15625)⟩, ⟨139, true, (377819/1000000)⟩, ⟨349, true, (387217/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [19, 95, 10, 96, 59], ⟨236, true, (103543/1000000)⟩⟩, ⟨.polynomial 49, [16, 93, 13, 99, 68], ⟨48, true, (112867/1000000)⟩⟩, ⟨.polynomial 73, [13, 7, 105, 102, 39], ⟨245, true, (27971/125000)⟩⟩, ⟨.polynomial 3, [14, 93, 106, 11, 40], ⟨247, true, (67027/250000)⟩⟩, ⟨.polynomial 51, [15, 8, 107, 11, 41], ⟨249, true, (387271/1000000)⟩⟩, ⟨.polynomial 74, [108, 94, 52, 56, 29], ⟨248, true, (4827/40000)⟩⟩, ⟨.polynomial 4, [15, 98, 104, 11, 73], ⟨148, true, (125349/1000000)⟩⟩, ⟨.polynomial 5, [119, 11, 112, 110, 75], ⟨14, true, (24193/200000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (24193/200000)⟩, ⟨148, true, (125349/1000000)⟩, ⟨248, true, (4827/40000)⟩, ⟨249, true, (387271/1000000)⟩, ⟨247, true, (67027/250000)⟩, ⟨245, true, (27971/125000)⟩, ⟨48, true, (112867/1000000)⟩, ⟨236, true, (103543/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨14, true, (24193/200000)⟩, ⟨148, true, (125349/1000000)⟩, ⟨248, true, (4827/40000)⟩, ⟨249, true, (387271/1000000)⟩, ⟨247, true, (67027/250000)⟩, ⟨245, true, (27971/125000)⟩, ⟨48, true, (112867/1000000)⟩, ⟨236, true, (103543/1000000)⟩, ⟨239, true, (86749/250000)⟩, ⟨36, true, (94821/1000000)⟩, ⟨24, true, (6777/40000)⟩, ⟨158, true, (320007/1000000)⟩, ⟨145, true, (5068/15625)⟩, ⟨349, true, (387217/1000000)⟩, ⟨347, true, (18213/50000)⟩, ⟨134, true, (451441/1000000)⟩, ⟨45, true, (345127/1000000)⟩, ⟨39, true, (19763/50000)⟩, ⟨35, true, (450547/1000000)⟩, ⟨25, true, (329371/1000000)⟩, ⟨457, true, (8647/62500)⟩, ⟨237, true, (146159/500000)⟩, ⟨347, false, (551863/1000000)⟩, ⟨146, true, (255233/1000000)⟩, ⟨46, true, (167413/1000000)⟩, ⟨179, true, (123553/1000000)⟩, ⟨247, false, (291933/500000)⟩, ⟨145, false, (556771/1000000)⟩, ⟨134, false, (42771/62500)⟩, ⟨123, true, (155139/500000)⟩, ⟨138, true, (71269/200000)⟩, ⟨13, true, (123/1000)⟩, ⟨568, true, (30723/250000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 20, 21, 22, 24, 26, 27, 28, 38, 39, 41, 43, 44, 45, 46, 48, 52, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [77, 82, 64, 19, 4, 83, 50], ⟨127, true, (137733/1000000)⟩⟩, ⟨.polynomial 8, [16, 83, 65, 19, 15, 84, 51], ⟨137, true, (42667/250000)⟩⟩, ⟨.polynomial 52, [16, 83, 69, 18, 15, 84, 55], ⟨479, true, (58177/500000)⟩⟩, ⟨.polynomial 54, [80, 73, 67, 10, 2, 76, 29], ⟨136, true, (106033/1000000)⟩⟩, ⟨.polynomial 55, [67, 25, 79, 18, 6, 74, 38], ⟨246, true, (140491/1000000)⟩⟩, ⟨.polynomial 10, [24, 69, 81, 5, 87, 82, 32], ⟨27, true, (73057/500000)⟩⟩, ⟨.polynomial 75, [37, 3, 85, 20, 23, 70, 47], ⟨47, true, (123111/1000000)⟩⟩, ⟨.polynomial 15, [92, 39, 25, 82, 26, 76, 53], ⟨68, true, (6969/62500)⟩⟩]
def state19 : List Endpoint := [⟨68, true, (6969/62500)⟩, ⟨47, true, (123111/1000000)⟩, ⟨27, true, (73057/500000)⟩, ⟨246, true, (140491/1000000)⟩, ⟨136, true, (106033/1000000)⟩, ⟨479, true, (58177/500000)⟩, ⟨137, true, (42667/250000)⟩, ⟨127, true, (137733/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [23, 83, 85, 77, 37, 71, 55], ⟨168, true, (8357/50000)⟩⟩, ⟨.polynomial 17, [83, 0, 21, 78, 80, 72, 37], ⟨568, true, (131921/1000000)⟩⟩, ⟨.polynomial 59, [49, 94, 39], ⟨13, true, (77139/500000)⟩⟩, ⟨.polynomial 19, [5, 93, 87], ⟨25, true, (166057/500000)⟩⟩, ⟨.polynomial 20, [21, 36, 85], ⟨34, true, (177617/500000)⟩⟩, ⟨.polynomial 60, [6, 95, 33], ⟨45, true, (354463/1000000)⟩⟩, ⟨.polynomial 61, [21, 9, 87], ⟨234, true, (168517/500000)⟩⟩, ⟨.polynomial 63, [88, 11, 38], ⟨134, true, (227133/500000)⟩⟩]
def state20 : List Endpoint := [⟨134, true, (227133/500000)⟩, ⟨234, true, (168517/500000)⟩, ⟨45, true, (354463/1000000)⟩, ⟨34, true, (177617/500000)⟩, ⟨25, true, (166057/500000)⟩, ⟨13, true, (77139/500000)⟩, ⟨568, true, (131921/1000000)⟩, ⟨168, true, (8357/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 76, [44, 54, 46], ⟨148, false, (576991/1000000)⟩⟩, ⟨.polynomial 64, [13, 86, 8], ⟨138, true, (366173/1000000)⟩⟩, ⟨.polynomial 66, [82, 15, 43], ⟨149, true, (332907/1000000)⟩⟩, ⟨.polynomial 67, [40, 58], ⟨37, true, (221167/1000000)⟩⟩, ⟨.polynomial 26, [34, 62], ⟨357, true, (9957/62500)⟩⟩, ⟨.polynomial 27, [6], ⟨123, true, (168517/500000)⟩⟩, ⟨.polynomial 28, [34], ⟨134, false, (10557/15625)⟩⟩, ⟨.polynomial 28, [7], ⟨145, false, (272867/500000)⟩⟩]
def state21 : List Endpoint := [⟨145, false, (272867/500000)⟩, ⟨134, false, (10557/15625)⟩, ⟨123, true, (168517/500000)⟩, ⟨357, true, (9957/62500)⟩, ⟨37, true, (221167/1000000)⟩, ⟨149, true, (332907/1000000)⟩, ⟨138, true, (366173/1000000)⟩, ⟨148, false, (576991/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 100, 106, 18, 30, 26, 90], ⟨478, true, (99407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [78, 4, 107, 5, 80, 10, 68], ⟨247, false, (145257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [78, 95, 18, 35, 12, 100, 92], ⟨456, true, (28231/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [77, 47, 109, 20, 106, 8, 87], ⟨179, true, (25067/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [73, 97, 103, 35, 38, 15, 34], ⟨46, true, (17701/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [74, 98, 104, 36, 106, 13, 30], ⟨146, true, (260101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [75, 99, 105, 37, 34, 44, 5], ⟨467, true, (96219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [76, 100, 106, 38, 34, 44, 93], ⟨469, true, (219277/1000000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (219277/1000000)⟩, ⟨467, true, (96219/500000)⟩, ⟨146, true, (260101/1000000)⟩, ⟨46, true, (17701/100000)⟩, ⟨179, true, (25067/200000)⟩, ⟨456, true, (28231/200000)⟩, ⟨247, false, (145257/250000)⟩, ⟨478, true, (99407/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [77, 101, 107, 39, 31, 30, 89], ⟨167, true, (3727/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 3, 29, 106, 74, 73], ⟨169, false, (577069/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [56, 3, 104, 107, 21, 14], ⟨36, true, (19427/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [57, 4, 105, 108, 20, 56], ⟨236, true, (53029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [58, 5, 106, 109, 13, 100], ⟨146, false, (6754/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [13, 98, 101, 57, 47, 25, 121], ⟨27, true, (146771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 99, 102, 58, 25, 56, 27], ⟨37, true, (239011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 100, 103, 59, 81, 16], ⟨347, false, (543457/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, false, (543457/1000000)⟩, ⟨37, true, (239011/1000000)⟩, ⟨27, true, (146771/1000000)⟩, ⟨146, false, (6754/15625)⟩, ⟨236, true, (53029/500000)⟩, ⟨36, true, (19427/200000)⟩, ⟨169, false, (577069/1000000)⟩, ⟨167, true, (3727/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨347, false, (543457/1000000)⟩, ⟨37, true, (239011/1000000)⟩, ⟨27, true, (146771/1000000)⟩, ⟨146, false, (6754/15625)⟩, ⟨236, true, (53029/500000)⟩, ⟨36, true, (19427/200000)⟩, ⟨169, false, (577069/1000000)⟩, ⟨167, true, (3727/31250)⟩, ⟨469, true, (219277/1000000)⟩, ⟨467, true, (96219/500000)⟩, ⟨146, true, (260101/1000000)⟩, ⟨46, true, (17701/100000)⟩, ⟨179, true, (25067/200000)⟩, ⟨456, true, (28231/200000)⟩, ⟨247, false, (145257/250000)⟩, ⟨145, false, (272867/500000)⟩, ⟨134, false, (10557/15625)⟩, ⟨123, true, (168517/500000)⟩, ⟨357, true, (9957/62500)⟩, ⟨138, true, (366173/1000000)⟩, ⟨148, false, (576991/1000000)⟩, ⟨234, true, (168517/500000)⟩, ⟨13, true, (77139/500000)⟩, ⟨568, true, (131921/1000000)⟩, ⟨47, true, (123111/1000000)⟩, ⟨246, true, (140491/1000000)⟩, ⟨136, true, (106033/1000000)⟩, ⟨479, true, (58177/500000)⟩, ⟨137, true, (42667/250000)⟩, ⟨148, true, (125349/1000000)⟩, ⟨245, true, (27971/125000)⟩, ⟨239, true, (86749/250000)⟩, ⟨158, true, (320007/1000000)⟩, ⟨145, true, (5068/15625)⟩, ⟨457, true, (8647/62500)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 25, 29, 30, 33, 35, 36, 37, 38, 41, 45, 48, 51, 52, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [15, 63, 66, 34, 39, 20], ⟨478, false, (422771/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [43, 13, 28, 67, 22, 18, 32], ⟨237, true, (338643/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 60, 14, 9, 35, 15, 69], ⟨457, true, (140743/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 61, 15, 10, 35, 26, 63], ⟨578, true, (138037/1000000)⟩⟩, ⟨.polynomial 35, [6, 87, 81], ⟨25, true, (332771/1000000)⟩⟩, ⟨.polynomial 36, [10, 16, 80], ⟨34, true, (73429/200000)⟩⟩, ⟨.polynomial 68, [7, 89, 24], ⟨35, true, (491323/1000000)⟩⟩, ⟨.polynomial 37, [8, 86, 76], ⟨39, true, (425011/1000000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (425011/1000000)⟩, ⟨35, true, (491323/1000000)⟩, ⟨34, true, (73429/200000)⟩, ⟨25, true, (332771/1000000)⟩, ⟨578, true, (138037/1000000)⟩, ⟨457, true, (140743/1000000)⟩, ⟨237, true, (338643/1000000)⟩, ⟨478, false, (422771/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [32, 91, 5], ⟨45, true, (178427/500000)⟩⟩, ⟨.polynomial 69, [13, 34, 84], ⟨234, true, (339549/1000000)⟩⟩, ⟨.polynomial 39, [85, 36, 20], ⟨134, true, (229567/500000)⟩⟩, ⟨.polynomial 40, [86, 83, 20], ⟨347, true, (189219/500000)⟩⟩, ⟨.polynomial 41, [87, 82, 20], ⟨349, true, (405277/1000000)⟩⟩, ⟨.polynomial 42, [41, 82, 25], ⟨139, true, (389003/1000000)⟩⟩, ⟨.polynomial 44, [11, 80, 77], ⟨145, true, (326743/1000000)⟩⟩, ⟨.polynomial 45, [81, 42, 27], ⟨149, true, (334689/1000000)⟩⟩]
def state25 : List Endpoint := [⟨149, true, (334689/1000000)⟩, ⟨145, true, (326743/1000000)⟩, ⟨139, true, (389003/1000000)⟩, ⟨349, true, (405277/1000000)⟩, ⟨347, true, (189219/500000)⟩, ⟨134, true, (229567/500000)⟩, ⟨234, true, (339549/1000000)⟩, ⟨45, true, (178427/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [79, 12, 75], ⟨158, true, (324037/1000000)⟩⟩, ⟨.polynomial 77, [103, 47, 12, 7, 65], ⟨24, true, (35539/200000)⟩⟩, ⟨.polynomial 72, [12, 90, 19, 93, 18], ⟨36, true, (103729/1000000)⟩⟩, ⟨.polynomial 47, [9, 5, 36, 6, 35], ⟨239, true, (397659/1000000)⟩⟩, ⟨.polynomial 78, [10, 92, 18, 95, 20], ⟨236, true, (14507/125000)⟩⟩, ⟨.polynomial 49, [15, 89, 12, 95, 65], ⟨48, true, (5849/50000)⟩⟩, ⟨.polynomial 3, [12, 88, 100, 10, 38], ⟨247, true, (142229/500000)⟩⟩, ⟨.polynomial 51, [13, 7, 101, 10, 39], ⟨249, true, (422779/1000000)⟩⟩]
def state26 : List Endpoint := [⟨249, true, (422779/1000000)⟩, ⟨247, true, (142229/500000)⟩, ⟨48, true, (5849/50000)⟩, ⟨236, true, (14507/125000)⟩, ⟨239, true, (397659/1000000)⟩, ⟨36, true, (103729/1000000)⟩, ⟨24, true, (35539/200000)⟩, ⟨158, true, (324037/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [102, 37, 49, 9, 27], ⟨245, true, (30599/125000)⟩⟩, ⟨.polynomial 74, [103, 90, 50, 54, 28], ⟨248, true, (66027/500000)⟩⟩, ⟨.polynomial 4, [15, 94, 100, 11, 46], ⟨345, true, (31667/250000)⟩⟩, ⟨.polynomial 4, [16, 95, 101, 12, 71], ⟨148, true, (63489/500000)⟩⟩, ⟨.polynomial 80, [50, 12, 108, 17, 71], ⟨14, true, (34179/250000)⟩⟩, ⟨.polynomial 7, [107, 112, 95, 24, 6, 113, 81], ⟨127, true, (28079/200000)⟩⟩, ⟨.polynomial 8, [19, 113, 96, 23, 18, 114, 82], ⟨137, true, (179111/1000000)⟩⟩, ⟨.polynomial 52, [19, 113, 100, 22, 18, 114, 86], ⟨479, true, (121019/1000000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (121019/1000000)⟩, ⟨137, true, (179111/1000000)⟩, ⟨127, true, (28079/200000)⟩, ⟨14, true, (34179/250000)⟩, ⟨148, true, (63489/500000)⟩, ⟨345, true, (31667/250000)⟩, ⟨248, true, (66027/500000)⟩, ⟨245, true, (30599/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [110, 104, 98, 11, 2, 107, 46], ⟨136, true, (5449/50000)⟩⟩, ⟨.polynomial 55, [98, 31, 109, 21, 7, 105, 69], ⟨246, true, (38371/250000)⟩⟩, ⟨.polynomial 10, [29, 100, 111, 5, 117, 112, 49], ⟨27, true, (38083/250000)⟩⟩, ⟨.polynomial 81, [118, 19, 96, 6, 117, 101, 50], ⟨79, true, (96181/1000000)⟩⟩, ⟨.polynomial 75, [58, 4, 116, 24, 28, 102, 79], ⟨47, true, (135349/1000000)⟩⟩, ⟨.polynomial 15, [123, 60, 30, 113, 32, 108, 85], ⟨68, true, (4723/40000)⟩⟩, ⟨.polynomial 16, [27, 114, 116, 109, 55, 103, 87], ⟨168, true, (85997/500000)⟩⟩, ⟨.polynomial 58, [27, 115, 16, 110, 37, 104, 88], ⟨678, true, (17641/125000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (17641/125000)⟩, ⟨168, true, (85997/500000)⟩, ⟨68, true, (4723/40000)⟩, ⟨47, true, (135349/1000000)⟩, ⟨79, true, (96181/1000000)⟩, ⟨27, true, (38083/250000)⟩, ⟨246, true, (38371/250000)⟩, ⟨136, true, (5449/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨678, true, (17641/125000)⟩, ⟨168, true, (85997/500000)⟩, ⟨68, true, (4723/40000)⟩, ⟨47, true, (135349/1000000)⟩, ⟨79, true, (96181/1000000)⟩, ⟨27, true, (38083/250000)⟩, ⟨246, true, (38371/250000)⟩, ⟨136, true, (5449/50000)⟩, ⟨479, true, (121019/1000000)⟩, ⟨137, true, (179111/1000000)⟩, ⟨127, true, (28079/200000)⟩, ⟨148, true, (63489/500000)⟩, ⟨345, true, (31667/250000)⟩, ⟨248, true, (66027/500000)⟩, ⟨245, true, (30599/125000)⟩, ⟨249, true, (422779/1000000)⟩, ⟨247, true, (142229/500000)⟩, ⟨48, true, (5849/50000)⟩, ⟨236, true, (14507/125000)⟩, ⟨239, true, (397659/1000000)⟩, ⟨36, true, (103729/1000000)⟩, ⟨24, true, (35539/200000)⟩, ⟨158, true, (324037/1000000)⟩, ⟨145, true, (326743/1000000)⟩, ⟨349, true, (405277/1000000)⟩, ⟨347, true, (189219/500000)⟩, ⟨457, true, (140743/1000000)⟩, ⟨237, true, (338643/1000000)⟩, ⟨478, false, (422771/1000000)⟩, ⟨347, false, (543457/1000000)⟩, ⟨146, true, (260101/1000000)⟩, ⟨46, true, (17701/100000)⟩, ⟨179, true, (25067/200000)⟩, ⟨134, false, (10557/15625)⟩, ⟨123, true, (168517/500000)⟩, ⟨357, true, (9957/62500)⟩, ⟨138, true, (366173/1000000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 37, 38, 39, 40, 50, 51, 52, 56, 57, 58, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 17, [12, 1, 23, 73, 75, 67, 33], ⟨568, true, (67819/500000)⟩⟩, ⟨.polynomial 59, [44, 87, 35], ⟨13, true, (90517/500000)⟩⟩, ⟨.polynomial 82, [45, 7, 29], ⟨37, true, (9679/40000)⟩⟩, ⟨.polynomial 19, [8, 87, 82], ⟨25, true, (84583/250000)⟩⟩, ⟨.polynomial 20, [24, 35, 81], ⟨34, true, (373739/1000000)⟩⟩, ⟨.polynomial 83, [2, 89, 40], ⟨35, true, (494287/1000000)⟩⟩, ⟨.polynomial 60, [9, 90, 32], ⟨45, true, (92273/250000)⟩⟩, ⟨.polynomial 61, [25, 13, 84], ⟨234, true, (18127/50000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (18127/50000)⟩, ⟨45, true, (92273/250000)⟩, ⟨35, true, (494287/1000000)⟩, ⟨34, true, (373739/1000000)⟩, ⟨25, true, (84583/250000)⟩, ⟨37, true, (9679/40000)⟩, ⟨13, true, (90517/500000)⟩, ⟨568, true, (67819/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [85, 15, 38], ⟨134, true, (462081/1000000)⟩⟩, ⟨.polynomial 76, [42, 51, 45], ⟨148, false, (22339/40000)⟩⟩, ⟨.polynomial 84, [45, 19, 75], ⟨135, true, (431423/1000000)⟩⟩, ⟨.polynomial 65, [85, 84, 11], ⟨378, true, (40891/125000)⟩⟩, ⟨.polynomial 66, [80, 20, 44], ⟨149, true, (169677/500000)⟩⟩, ⟨.polynomial 67, [40, 56], ⟨37, true, (32027/125000)⟩⟩, ⟨.polynomial 26, [39, 60], ⟨357, true, (165513/1000000)⟩⟩, ⟨.polynomial 27, [7], ⟨123, true, (18127/50000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (18127/50000)⟩, ⟨357, true, (165513/1000000)⟩, ⟨37, true, (32027/125000)⟩, ⟨149, true, (169677/500000)⟩, ⟨378, true, (40891/125000)⟩, ⟨135, true, (431423/1000000)⟩, ⟨148, false, (22339/40000)⟩, ⟨134, true, (462081/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [39], ⟨134, false, (673257/1000000)⟩⟩, ⟨.polynomial 28, [8], ⟨145, false, (537919/1000000)⟩⟩, ⟨.polynomial 85, [7], ⟨345, false, (568577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 98, 103, 24, 36, 32, 89], ⟨478, true, (20299/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [77, 5, 104, 6, 79, 12, 67], ⟨247, false, (578321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [77, 94, 23, 41, 14, 33, 91], ⟨456, true, (36129/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 48, 106, 25, 103, 9, 86], ⟨179, true, (31551/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [72, 96, 101, 41, 44, 18, 40], ⟨46, true, (185103/1000000)⟩⟩]
def state31 : List Endpoint := [⟨46, true, (185103/1000000)⟩, ⟨179, true, (31551/250000)⟩, ⟨456, true, (36129/250000)⟩, ⟨247, false, (578321/1000000)⟩, ⟨478, true, (20299/200000)⟩, ⟨345, false, (568577/1000000)⟩, ⟨145, false, (537919/1000000)⟩, ⟨134, false, (673257/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [73, 97, 102, 42, 104, 15, 35], ⟨146, true, (65677/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [74, 98, 103, 43, 41, 50, 5], ⟨467, true, (200181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [75, 99, 104, 44, 41, 50, 92], ⟨469, true, (230771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [76, 100, 105, 45, 37, 36, 88], ⟨167, true, (121647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 3, 35, 105, 73, 72], ⟨169, false, (576167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [58, 3, 103, 106, 24, 15], ⟨36, true, (53901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [59, 4, 104, 107, 22, 57], ⟨236, true, (119991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [60, 5, 105, 108, 22, 40], ⟨136, true, (4389/40000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (4389/40000)⟩, ⟨236, true, (119991/1000000)⟩, ⟨36, true, (53901/500000)⟩, ⟨169, false, (576167/1000000)⟩, ⟨167, true, (121647/1000000)⟩, ⟨469, true, (230771/1000000)⟩, ⟨467, true, (200181/1000000)⟩, ⟨146, true, (65677/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨136, true, (4389/40000)⟩, ⟨236, true, (119991/1000000)⟩, ⟨36, true, (53901/500000)⟩, ⟨169, false, (576167/1000000)⟩, ⟨167, true, (121647/1000000)⟩, ⟨469, true, (230771/1000000)⟩, ⟨467, true, (200181/1000000)⟩, ⟨146, true, (65677/250000)⟩, ⟨46, true, (185103/1000000)⟩, ⟨179, true, (31551/250000)⟩, ⟨456, true, (36129/250000)⟩, ⟨247, false, (578321/1000000)⟩, ⟨345, false, (568577/1000000)⟩, ⟨145, false, (537919/1000000)⟩, ⟨134, false, (673257/1000000)⟩, ⟨123, true, (18127/50000)⟩, ⟨357, true, (165513/1000000)⟩, ⟨378, true, (40891/125000)⟩, ⟨148, false, (22339/40000)⟩, ⟨234, true, (18127/50000)⟩, ⟨35, true, (494287/1000000)⟩, ⟨34, true, (373739/1000000)⟩, ⟨25, true, (84583/250000)⟩, ⟨13, true, (90517/500000)⟩, ⟨568, true, (67819/500000)⟩, ⟨68, true, (4723/40000)⟩, ⟨47, true, (135349/1000000)⟩, ⟨79, true, (96181/1000000)⟩, ⟨246, true, (38371/250000)⟩, ⟨479, true, (121019/1000000)⟩, ⟨137, true, (179111/1000000)⟩, ⟨148, true, (63489/500000)⟩, ⟨245, true, (30599/125000)⟩, ⟨239, true, (397659/1000000)⟩, ⟨158, true, (324037/1000000)⟩, ⟨145, true, (326743/1000000)⟩, ⟨457, true, (140743/1000000)⟩, ⟨478, false, (422771/1000000)⟩, ⟨347, false, (543457/1000000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 28, 30, 31, 34, 35, 36, 38, 40, 41, 43, 46, 51, 54, 55, 58, 60, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [38, 6, 73, 75, 14, 67], ⟨146, false, (213459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [39, 7, 74, 76, 45, 38], ⟨468, false, (17901/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 66, 69, 38, 23, 22, 25], ⟨37, true, (67127/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 67, 70, 39, 15, 17], ⟨347, false, (538761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [17, 68, 71, 40, 47, 22], ⟨478, false, (408417/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [51, 14, 34, 72, 24, 20, 38], ⟨237, true, (184107/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 65, 15, 10, 41, 16, 74], ⟨457, true, (35503/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 66, 16, 11, 41, 31, 68], ⟨578, true, (139631/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (139631/1000000)⟩, ⟨457, true, (35503/250000)⟩, ⟨237, true, (184107/500000)⟩, ⟨478, false, (408417/1000000)⟩, ⟨347, false, (538761/1000000)⟩, ⟨37, true, (67127/250000)⟩, ⟨468, false, (17901/62500)⟩, ⟨146, false, (213459/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [10, 16, 83], ⟨34, true, (77181/200000)⟩⟩, ⟨.polynomial 68, [6, 91, 25], ⟨35, true, (527021/1000000)⟩⟩, ⟨.polynomial 86, [12, 35, 82], ⟨38, true, (318877/1000000)⟩⟩, ⟨.polynomial 37, [8, 38, 81], ⟨39, true, (457689/1000000)⟩⟩, ⟨.polynomial 38, [38, 94, 5], ⟨45, true, (370361/1000000)⟩⟩, ⟨.polynomial 69, [14, 41, 88], ⟨234, true, (14659/40000)⟩⟩, ⟨.polynomial 39, [89, 14, 21], ⟨134, true, (465433/1000000)⟩⟩, ⟨.polynomial 40, [90, 88, 21], ⟨347, true, (386181/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (386181/1000000)⟩, ⟨134, true, (465433/1000000)⟩, ⟨234, true, (14659/40000)⟩, ⟨45, true, (370361/1000000)⟩, ⟨39, true, (457689/1000000)⟩, ⟨38, true, (318877/1000000)⟩, ⟨35, true, (527021/1000000)⟩, ⟨34, true, (77181/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [91, 87, 21], ⟨349, true, (416771/1000000)⟩⟩, ⟨.polynomial 87, [33, 47, 81], ⟨135, true, (54703/125000)⟩⟩, ⟨.polynomial 42, [48, 88, 27], ⟨139, true, (79663/200000)⟩⟩, ⟨.polynomial 44, [12, 86, 83], ⟨145, true, (82003/250000)⟩⟩, ⟨.polynomial 45, [87, 49, 29], ⟨149, true, (340223/1000000)⟩⟩, ⟨.polynomial 46, [85, 13, 81], ⟨158, true, (325631/1000000)⟩⟩, ⟨.polynomial 77, [107, 54, 44, 8, 72], ⟨24, true, (97449/500000)⟩⟩, ⟨.polynomial 72, [14, 96, 20, 98, 19], ⟨36, true, (112963/1000000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (112963/1000000)⟩, ⟨24, true, (97449/500000)⟩, ⟨158, true, (325631/1000000)⟩, ⟨149, true, (340223/1000000)⟩, ⟨145, true, (82003/250000)⟩, ⟨139, true, (79663/200000)⟩, ⟨135, true, (54703/125000)⟩, ⟨349, true, (416771/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [10, 5, 39, 7, 38], ⟨239, true, (441241/1000000)⟩⟩, ⟨.polynomial 78, [11, 98, 19, 100, 21], ⟨236, true, (6341/50000)⟩⟩, ⟨.polynomial 49, [17, 95, 13, 100, 38], ⟨48, true, (123699/1000000)⟩⟩, ⟨.polynomial 3, [13, 94, 105, 11, 41], ⟨247, true, (294069/1000000)⟩⟩, ⟨.polynomial 51, [14, 7, 106, 11, 42], ⟨249, true, (111981/250000)⟩⟩, ⟨.polynomial 79, [107, 39, 57, 9, 28], ⟨245, true, (52319/200000)⟩⟩, ⟨.polynomial 74, [108, 96, 58, 61, 29], ⟨248, true, (69053/500000)⟩⟩, ⟨.polynomial 4, [16, 100, 105, 11, 49], ⟨345, true, (4129/31250)⟩⟩]
def state36 : List Endpoint := [⟨345, true, (4129/31250)⟩, ⟨248, true, (69053/500000)⟩, ⟨245, true, (52319/200000)⟩, ⟨249, true, (111981/250000)⟩, ⟨247, true, (294069/1000000)⟩, ⟨48, true, (123699/1000000)⟩, ⟨236, true, (6341/50000)⟩, ⟨239, true, (441241/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [17, 101, 106, 12, 44], ⟨148, true, (6489/50000)⟩⟩, ⟨.polynomial 80, [56, 12, 112, 18, 80], ⟨14, true, (30399/200000)⟩⟩, ⟨.polynomial 88, [49, 116, 64, 56, 28, 117, 91], ⟨127, true, (73337/500000)⟩⟩, ⟨.polynomial 8, [20, 117, 102, 25, 19, 118, 89], ⟨137, true, (23227/125000)⟩⟩, ⟨.polynomial 52, [20, 117, 106, 23, 19, 118, 93], ⟨479, true, (124493/1000000)⟩⟩, ⟨.polynomial 54, [115, 110, 104, 11, 2, 112, 48], ⟨136, true, (112231/1000000)⟩⟩, ⟨.polynomial 55, [104, 32, 114, 22, 7, 111, 78], ⟨246, true, (161323/1000000)⟩⟩, ⟨.polynomial 10, [61, 106, 116, 5, 121, 117, 52], ⟨27, true, (39537/250000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (39537/250000)⟩, ⟨246, true, (161323/1000000)⟩, ⟨136, true, (112231/1000000)⟩, ⟨479, true, (124493/1000000)⟩, ⟨137, true, (23227/125000)⟩, ⟨127, true, (73337/500000)⟩, ⟨14, true, (30399/200000)⟩, ⟨148, true, (6489/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨27, true, (39537/250000)⟩, ⟨246, true, (161323/1000000)⟩, ⟨136, true, (112231/1000000)⟩, ⟨479, true, (124493/1000000)⟩, ⟨137, true, (23227/125000)⟩, ⟨127, true, (73337/500000)⟩, ⟨14, true, (30399/200000)⟩, ⟨148, true, (6489/50000)⟩, ⟨345, true, (4129/31250)⟩, ⟨248, true, (69053/500000)⟩, ⟨245, true, (52319/200000)⟩, ⟨249, true, (111981/250000)⟩, ⟨247, true, (294069/1000000)⟩, ⟨48, true, (123699/1000000)⟩, ⟨236, true, (6341/50000)⟩, ⟨239, true, (441241/1000000)⟩, ⟨36, true, (112963/1000000)⟩, ⟨24, true, (97449/500000)⟩, ⟨158, true, (325631/1000000)⟩, ⟨149, true, (340223/1000000)⟩, ⟨145, true, (82003/250000)⟩, ⟨135, true, (54703/125000)⟩, ⟨349, true, (416771/1000000)⟩, ⟨347, true, (386181/1000000)⟩, ⟨134, true, (465433/1000000)⟩, ⟨39, true, (457689/1000000)⟩, ⟨38, true, (318877/1000000)⟩, ⟨35, true, (527021/1000000)⟩, ⟨578, true, (139631/1000000)⟩, ⟨457, true, (35503/250000)⟩, ⟨237, true, (184107/500000)⟩, ⟨478, false, (408417/1000000)⟩, ⟨347, false, (538761/1000000)⟩, ⟨37, true, (67127/250000)⟩, ⟨468, false, (17901/62500)⟩, ⟨146, false, (213459/500000)⟩, ⟨146, true, (65677/250000)⟩, ⟨46, true, (185103/1000000)⟩, ⟨179, true, (31551/250000)⟩, ⟨345, false, (568577/1000000)⟩, ⟨145, false, (537919/1000000)⟩, ⟨134, false, (673257/1000000)⟩, ⟨123, true, (18127/50000)⟩, ⟨357, true, (165513/1000000)⟩, ⟨378, true, (40891/125000)⟩, ⟨25, true, (84583/250000)⟩, ⟨13, true, (90517/500000)⟩, ⟨568, true, (67819/500000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 47, 48, 49, 52, 53, 54, 55, 56, 57, 62, 63, 64, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 89, [33, 7, 44, 6, 26, 75, 41], ⟨78, true, (169659/1000000)⟩⟩, ⟨.polynomial 81, [91, 20, 71, 7, 90, 76, 41], ⟨79, true, (101177/1000000)⟩⟩, ⟨.polynomial 75, [48, 5, 89, 25, 27, 77, 57], ⟨47, true, (146401/1000000)⟩⟩, ⟨.polynomial 15, [96, 50, 30, 87, 48, 83, 61], ⟨68, true, (12363/100000)⟩⟩, ⟨.polynomial 16, [28, 88, 90, 84, 46, 78, 63], ⟨168, true, (44119/250000)⟩⟩, ⟨.polynomial 58, [28, 89, 17, 85, 35, 79, 64], ⟨678, true, (7387/50000)⟩⟩, ⟨.polynomial 17, [14, 1, 26, 86, 27, 80, 47], ⟨568, true, (70197/500000)⟩⟩, ⟨.polynomial 59, [60, 99, 49], ⟨13, true, (10327/50000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (10327/50000)⟩, ⟨568, true, (70197/500000)⟩, ⟨678, true, (7387/50000)⟩, ⟨168, true, (44119/250000)⟩, ⟨68, true, (12363/100000)⟩, ⟨47, true, (146401/1000000)⟩, ⟨79, true, (101177/1000000)⟩, ⟨78, true, (169659/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [61, 8, 38], ⟨37, true, (138681/500000)⟩⟩, ⟨.polynomial 19, [9, 99, 94], ⟨25, true, (86037/250000)⟩⟩, ⟨.polynomial 20, [26, 47, 93], ⟨34, true, (195533/500000)⟩⟩, ⟨.polynomial 83, [2, 101, 54], ⟨35, true, (4287/8000)⟩⟩, ⟨.polynomial 60, [9, 102, 41], ⟨45, true, (381413/1000000)⟩⟩, ⟨.polynomial 90, [103, 12, 41], ⟨58, true, (40229/100000)⟩⟩, ⟨.polynomial 61, [28, 15, 97], ⟨234, true, (381143/1000000)⟩⟩, ⟨.polynomial 63, [98, 17, 51], ⟨134, true, (467939/1000000)⟩⟩]
def state39 : List Endpoint := [⟨134, true, (467939/1000000)⟩, ⟨234, true, (381143/1000000)⟩, ⟨58, true, (40229/100000)⟩, ⟨45, true, (381413/1000000)⟩, ⟨35, true, (4287/8000)⟩, ⟨34, true, (195533/500000)⟩, ⟨25, true, (86037/250000)⟩, ⟨37, true, (138681/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 84, [59, 20, 88], ⟨135, true, (444329/1000000)⟩⟩, ⟨.polynomial 65, [98, 97, 11], ⟨378, true, (16687/50000)⟩⟩, ⟨.polynomial 91, [53, 52, 13], ⟨148, false, (268429/500000)⟩⟩, ⟨.polynomial 66, [94, 22, 57], ⟨149, true, (343697/1000000)⟩⟩, ⟨.polynomial 67, [50, 73], ⟨37, true, (27859/100000)⟩⟩, ⟨.polynomial 26, [44, 60], ⟨357, true, (21443/125000)⟩⟩, ⟨.polynomial 27, [7], ⟨123, true, (381143/1000000)⟩⟩, ⟨.polynomial 28, [43], ⟨134, false, (167997/250000)⟩⟩]
def state40 : List Endpoint := [⟨134, false, (167997/250000)⟩, ⟨123, true, (381143/1000000)⟩, ⟨357, true, (21443/125000)⟩, ⟨37, true, (27859/100000)⟩, ⟨149, true, (343697/1000000)⟩, ⟨148, false, (268429/500000)⟩, ⟨378, true, (16687/50000)⟩, ⟨135, true, (444329/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 28, [8], ⟨145, false, (532061/1000000)⟩⟩, ⟨.polynomial 85, [8], ⟨345, false, (555671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [92, 111, 116, 26, 39, 35, 103], ⟨478, true, (103217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [91, 107, 23, 43, 14, 35, 104], ⟨456, true, (37001/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [90, 57, 118, 25, 115, 8, 99], ⟨179, true, (126789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [86, 109, 113, 43, 46, 18, 42], ⟨46, true, (49087/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [87, 110, 114, 44, 20, 18, 16], ⟨56, true, (402301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [88, 111, 115, 45, 117, 15, 38], ⟨146, true, (53113/200000)⟩⟩]
def state41 : List Endpoint := [⟨146, true, (53113/200000)⟩, ⟨56, true, (402301/1000000)⟩, ⟨46, true, (49087/250000)⟩, ⟨179, true, (126789/1000000)⟩, ⟨456, true, (37001/250000)⟩, ⟨478, true, (103217/1000000)⟩, ⟨345, false, (555671/1000000)⟩, ⟨145, false, (532061/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨146, true, (53113/200000)⟩, ⟨56, true, (402301/1000000)⟩, ⟨46, true, (49087/250000)⟩, ⟨179, true, (126789/1000000)⟩, ⟨456, true, (37001/250000)⟩, ⟨478, true, (103217/1000000)⟩, ⟨345, false, (555671/1000000)⟩, ⟨145, false, (532061/1000000)⟩, ⟨134, false, (167997/250000)⟩, ⟨123, true, (381143/1000000)⟩, ⟨357, true, (21443/125000)⟩, ⟨37, true, (27859/100000)⟩, ⟨148, false, (268429/500000)⟩, ⟨378, true, (16687/50000)⟩, ⟨134, true, (467939/1000000)⟩, ⟨234, true, (381143/1000000)⟩, ⟨35, true, (4287/8000)⟩, ⟨34, true, (195533/500000)⟩, ⟨25, true, (86037/250000)⟩, ⟨13, true, (10327/50000)⟩, ⟨568, true, (70197/500000)⟩, ⟨68, true, (12363/100000)⟩, ⟨47, true, (146401/1000000)⟩, ⟨79, true, (101177/1000000)⟩, ⟨246, true, (161323/1000000)⟩, ⟨136, true, (112231/1000000)⟩, ⟨479, true, (124493/1000000)⟩, ⟨137, true, (23227/125000)⟩, ⟨127, true, (73337/500000)⟩, ⟨14, true, (30399/200000)⟩, ⟨148, true, (6489/50000)⟩, ⟨245, true, (52319/200000)⟩, ⟨249, true, (111981/250000)⟩, ⟨247, true, (294069/1000000)⟩, ⟨236, true, (6341/50000)⟩, ⟨239, true, (441241/1000000)⟩, ⟨158, true, (325631/1000000)⟩, ⟨145, true, (82003/250000)⟩, ⟨349, true, (416771/1000000)⟩, ⟨347, true, (386181/1000000)⟩, ⟨457, true, (35503/250000)⟩, ⟨237, true, (184107/500000)⟩, ⟨478, false, (408417/1000000)⟩, ⟨347, false, (538761/1000000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 20, 21, 22, 24, 25, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 50, 52, 54, 55, 61, 62, 63, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [53, 76, 80, 34, 33, 39, 5], ⟨467, true, (25611/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [54, 77, 81, 35, 33, 39, 70], ⟨469, true, (238633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [55, 78, 82, 36, 30, 29, 66], ⟨167, true, (124433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [11, 3, 28, 82, 62, 60, 86], ⟨69, false, (7103/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 4, 29, 83, 55, 54], ⟨169, false, (287699/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [48, 4, 82, 84, 22, 16], ⟨36, true, (57797/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 5, 83, 85, 25, 35, 90], ⟨16, true, (73181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [50, 6, 84, 86, 22, 48], ⟨236, true, (16169/125000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (16169/125000)⟩, ⟨16, true, (73181/500000)⟩, ⟨36, true, (57797/500000)⟩, ⟨169, false, (287699/500000)⟩, ⟨69, false, (7103/10000)⟩, ⟨167, true, (124433/1000000)⟩, ⟨469, true, (238633/1000000)⟩, ⟨467, true, (25611/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [51, 7, 85, 87, 22, 35], ⟨136, true, (2257/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [52, 8, 86, 88, 17, 80], ⟨146, false, (21197/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [53, 9, 87, 89, 58, 52], ⟨468, false, (69323/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 79, 82, 51, 28, 27, 30], ⟨37, true, (148179/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 80, 83, 52, 14, 13, 5], ⟨67, true, (39967/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 81, 84, 53, 19, 21], ⟨347, false, (534199/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [64, 17, 40, 85, 29, 23, 49], ⟨237, true, (390853/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 78, 18, 12, 52, 19, 87], ⟨457, true, (2236/15625)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (2236/15625)⟩, ⟨237, true, (390853/1000000)⟩, ⟨347, false, (534199/1000000)⟩, ⟨67, true, (39967/200000)⟩, ⟨37, true, (148179/500000)⟩, ⟨468, false, (69323/250000)⟩, ⟨146, false, (21197/50000)⟩, ⟨136, true, (2257/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 79, 19, 13, 52, 36, 81], ⟨578, true, (70521/500000)⟩⟩, ⟨.polynomial 36, [11, 19, 96], ⟨34, true, (202471/500000)⟩⟩, ⟨.polynomial 68, [6, 104, 28], ⟨35, true, (280451/500000)⟩⟩, ⟨.polynomial 86, [13, 40, 95], ⟨38, true, (5191/15625)⟩⟩, ⟨.polynomial 37, [8, 43, 94], ⟨39, true, (98107/200000)⟩⟩, ⟨.polynomial 38, [43, 107, 5], ⟨45, true, (76501/200000)⟩⟩, ⟨.polynomial 69, [14, 46, 101], ⟨234, true, (15347/40000)⟩⟩, ⟨.polynomial 39, [102, 14, 23], ⟨134, true, (94283/200000)⟩⟩]
def state44 : List Endpoint := [⟨134, true, (94283/200000)⟩, ⟨234, true, (15347/40000)⟩, ⟨45, true, (76501/200000)⟩, ⟨39, true, (98107/200000)⟩, ⟨38, true, (5191/15625)⟩, ⟨35, true, (280451/500000)⟩, ⟨34, true, (202471/500000)⟩, ⟨578, true, (70521/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨134, true, (94283/200000)⟩, ⟨234, true, (15347/40000)⟩, ⟨45, true, (76501/200000)⟩, ⟨39, true, (98107/200000)⟩, ⟨38, true, (5191/15625)⟩, ⟨35, true, (280451/500000)⟩, ⟨34, true, (202471/500000)⟩, ⟨578, true, (70521/500000)⟩, ⟨457, true, (2236/15625)⟩, ⟨237, true, (390853/1000000)⟩, ⟨347, false, (534199/1000000)⟩, ⟨67, true, (39967/200000)⟩, ⟨37, true, (148179/500000)⟩, ⟨468, false, (69323/250000)⟩, ⟨146, false, (21197/50000)⟩, ⟨69, false, (7103/10000)⟩, ⟨469, true, (238633/1000000)⟩, ⟨467, true, (25611/125000)⟩, ⟨146, true, (53113/200000)⟩, ⟨46, true, (49087/250000)⟩, ⟨179, true, (126789/1000000)⟩, ⟨456, true, (37001/250000)⟩, ⟨478, true, (103217/1000000)⟩, ⟨345, false, (555671/1000000)⟩, ⟨145, false, (532061/1000000)⟩, ⟨134, false, (167997/250000)⟩, ⟨123, true, (381143/1000000)⟩, ⟨357, true, (21443/125000)⟩, ⟨148, false, (268429/500000)⟩, ⟨378, true, (16687/50000)⟩, ⟨25, true, (86037/250000)⟩, ⟨13, true, (10327/50000)⟩, ⟨568, true, (70197/500000)⟩, ⟨246, true, (161323/1000000)⟩, ⟨479, true, (124493/1000000)⟩, ⟨137, true, (23227/125000)⟩, ⟨148, true, (6489/50000)⟩, ⟨245, true, (52319/200000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 42, 43, 44, 48, 50, 51, 54, 55, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 40, [71, 69, 17], ⟨347, true, (48861/125000)⟩⟩, ⟨.polynomial 41, [72, 68, 17], ⟨349, true, (424633/1000000)⟩⟩, ⟨.polynomial 87, [29, 37, 62], ⟨135, true, (11259/25000)⟩⟩, ⟨.polynomial 42, [38, 69, 23], ⟨139, true, (81121/200000)⟩⟩, ⟨.polynomial 44, [12, 67, 64], ⟨145, true, (20569/62500)⟩⟩, ⟨.polynomial 45, [68, 39, 25], ⟨149, true, (172141/500000)⟩⟩, ⟨.polynomial 77, [87, 43, 36, 7, 53], ⟨24, true, (41533/200000)⟩⟩, ⟨.polynomial 72, [13, 76, 19, 78, 17], ⟨36, true, (122091/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (122091/1000000)⟩, ⟨24, true, (41533/200000)⟩, ⟨149, true, (172141/500000)⟩, ⟨145, true, (20569/62500)⟩, ⟨139, true, (81121/200000)⟩, ⟨135, true, (11259/25000)⟩, ⟨349, true, (424633/1000000)⟩, ⟨347, true, (48861/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 47, [9, 4, 34, 6, 33], ⟨239, true, (118107/250000)⟩⟩, ⟨.polynomial 78, [10, 78, 18, 80, 19], ⟨236, true, (134839/1000000)⟩⟩, ⟨.polynomial 92, [36, 77, 0, 6, 55], ⟨136, true, (59853/500000)⟩⟩, ⟨.polynomial 49, [17, 76, 13, 81, 34], ⟨48, true, (131791/1000000)⟩⟩, ⟨.polynomial 3, [13, 75, 86, 11, 37], ⟨247, true, (149989/500000)⟩⟩, ⟨.polynomial 51, [14, 7, 87, 11, 38], ⟨249, true, (464761/1000000)⟩⟩, ⟨.polynomial 79, [88, 35, 47, 9, 28], ⟨245, true, (54681/200000)⟩⟩, ⟨.polynomial 74, [89, 77, 48, 51, 29], ⟨248, true, (14249/100000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (14249/100000)⟩, ⟨245, true, (54681/200000)⟩, ⟨249, true, (464761/1000000)⟩, ⟨247, true, (149989/500000)⟩, ⟨48, true, (131791/1000000)⟩, ⟨136, true, (59853/500000)⟩, ⟨236, true, (134839/1000000)⟩, ⟨239, true, (118107/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 4, [16, 81, 86, 11, 44], ⟨345, true, (69337/500000)⟩⟩, ⟨.polynomial 4, [17, 82, 87, 12, 40], ⟨148, true, (133979/1000000)⟩⟩, ⟨.polynomial 80, [49, 12, 93, 18, 62], ⟨14, true, (166593/1000000)⟩⟩, ⟨.polynomial 93, [54, 41, 48, 82, 29], ⟨178, true, (23501/250000)⟩⟩, ⟨.polynomial 88, [46, 98, 55, 50, 29, 99, 74], ⟨127, true, (154871/1000000)⟩⟩, ⟨.polynomial 8, [21, 99, 84, 26, 20, 100, 72], ⟨137, true, (191823/1000000)⟩⟩, ⟨.polynomial 52, [21, 99, 88, 24, 20, 100, 76], ⟨479, true, (31779/250000)⟩⟩, ⟨.polynomial 55, [85, 32, 95, 22, 7, 92, 62], ⟨246, true, (83529/500000)⟩⟩]
def state47 : List Endpoint := [⟨246, true, (83529/500000)⟩, ⟨479, true, (31779/250000)⟩, ⟨137, true, (191823/1000000)⟩, ⟨127, true, (154871/1000000)⟩, ⟨178, true, (23501/250000)⟩, ⟨14, true, (166593/1000000)⟩, ⟨148, true, (133979/1000000)⟩, ⟨345, true, (69337/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 10, [54, 87, 97, 5, 102, 98, 48], ⟨27, true, (81729/500000)⟩⟩, ⟨.polynomial 89, [37, 7, 54, 6, 29, 88, 50], ⟨78, true, (93901/500000)⟩⟩, ⟨.polynomial 81, [104, 20, 84, 7, 103, 89, 50], ⟨79, true, (6597/62500)⟩⟩, ⟨.polynomial 75, [58, 4, 102, 26, 30, 90, 71], ⟨47, true, (3137/20000)⟩⟩, ⟨.polynomial 15, [109, 60, 33, 100, 58, 96, 75], ⟨68, true, (807/6250)⟩⟩, ⟨.polynomial 16, [29, 101, 103, 97, 55, 91, 77], ⟨168, true, (8997/50000)⟩⟩, ⟨.polynomial 58, [29, 102, 17, 98, 39, 92, 78], ⟨678, true, (76213/500000)⟩⟩, ⟨.polynomial 17, [14, 1, 26, 99, 28, 93, 56], ⟨568, true, (145007/1000000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (145007/1000000)⟩, ⟨678, true, (76213/500000)⟩, ⟨168, true, (8997/50000)⟩, ⟨68, true, (807/6250)⟩, ⟨47, true, (3137/20000)⟩, ⟨79, true, (6597/62500)⟩, ⟨78, true, (93901/500000)⟩, ⟨27, true, (81729/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [74, 112, 58], ⟨13, true, (225143/1000000)⟩⟩, ⟨.polynomial 82, [75, 8, 42], ⟨37, true, (305311/1000000)⟩⟩, ⟨.polynomial 19, [9, 112, 107], ⟨25, true, (174729/500000)⟩⟩, ⟨.polynomial 20, [27, 54, 106], ⟨34, true, (411439/1000000)⟩⟩, ⟨.polynomial 83, [2, 114, 63], ⟨35, true, (113971/200000)⟩⟩, ⟨.polynomial 60, [9, 115, 45], ⟨45, true, (196477/500000)⟩⟩, ⟨.polynomial 90, [116, 12, 45], ⟨58, true, (105461/250000)⟩⟩, ⟨.polynomial 61, [29, 15, 110], ⟨234, true, (394897/1000000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (394897/1000000)⟩, ⟨58, true, (105461/250000)⟩, ⟨45, true, (196477/500000)⟩, ⟨35, true, (113971/200000)⟩, ⟨34, true, (411439/1000000)⟩, ⟨25, true, (174729/500000)⟩, ⟨37, true, (305311/1000000)⟩, ⟨13, true, (225143/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 63, [111, 29, 58], ⟨134, true, (478271/1000000)⟩⟩, ⟨.polynomial 84, [68, 19, 101], ⟨135, true, (456367/1000000)⟩⟩, ⟨.polynomial 65, [111, 110, 11], ⟨378, true, (169213/500000)⟩⟩, ⟨.polynomial 91, [57, 56, 13], ⟨148, false, (130323/250000)⟩⟩, ⟨.polynomial 66, [107, 21, 64], ⟨149, true, (69381/200000)⟩⟩, ⟨.polynomial 26, [44, 68], ⟨357, true, (89283/500000)⟩⟩, ⟨.polynomial 27, [6], ⟨123, true, (394897/1000000)⟩⟩, ⟨.polynomial 28, [42], ⟨134, false, (41931/62500)⟩⟩]
def state50 : List Endpoint := [⟨134, false, (41931/62500)⟩, ⟨123, true, (394897/1000000)⟩, ⟨357, true, (89283/500000)⟩, ⟨149, true, (69381/200000)⟩, ⟨148, false, (130323/250000)⟩, ⟨378, true, (169213/500000)⟩, ⟨135, true, (456367/1000000)⟩, ⟨134, true, (478271/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨134, false, (41931/62500)⟩, ⟨123, true, (394897/1000000)⟩, ⟨357, true, (89283/500000)⟩, ⟨149, true, (69381/200000)⟩, ⟨148, false, (130323/250000)⟩, ⟨378, true, (169213/500000)⟩, ⟨135, true, (456367/1000000)⟩, ⟨134, true, (478271/1000000)⟩, ⟨234, true, (394897/1000000)⟩, ⟨58, true, (105461/250000)⟩, ⟨45, true, (196477/500000)⟩, ⟨35, true, (113971/200000)⟩, ⟨34, true, (411439/1000000)⟩, ⟨25, true, (174729/500000)⟩, ⟨37, true, (305311/1000000)⟩, ⟨13, true, (225143/1000000)⟩, ⟨568, true, (145007/1000000)⟩, ⟨68, true, (807/6250)⟩, ⟨47, true, (3137/20000)⟩, ⟨79, true, (6597/62500)⟩, ⟨27, true, (81729/500000)⟩, ⟨246, true, (83529/500000)⟩, ⟨479, true, (31779/250000)⟩, ⟨137, true, (191823/1000000)⟩, ⟨127, true, (154871/1000000)⟩, ⟨178, true, (23501/250000)⟩, ⟨14, true, (166593/1000000)⟩, ⟨148, true, (133979/1000000)⟩, ⟨345, true, (69337/500000)⟩, ⟨248, true, (14249/100000)⟩, ⟨245, true, (54681/200000)⟩, ⟨249, true, (464761/1000000)⟩, ⟨247, true, (149989/500000)⟩, ⟨48, true, (131791/1000000)⟩, ⟨136, true, (59853/500000)⟩, ⟨236, true, (134839/1000000)⟩, ⟨239, true, (118107/250000)⟩, ⟨36, true, (122091/1000000)⟩, ⟨24, true, (41533/200000)⟩, ⟨145, true, (20569/62500)⟩, ⟨349, true, (424633/1000000)⟩, ⟨347, true, (48861/125000)⟩, ⟨457, true, (2236/15625)⟩, ⟨237, true, (390853/1000000)⟩, ⟨347, false, (534199/1000000)⟩, ⟨67, true, (39967/200000)⟩, ⟨69, false, (7103/10000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 46, 47, 56, 57, 58, 59, 63, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 28, [7], ⟨145, false, (521729/1000000)⟩⟩, ⟨.polynomial 85, [7], ⟨345, false, (543633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 84, 89, 22, 35, 31, 76], ⟨478, true, (52449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [65, 80, 20, 40, 13, 31, 77], ⟨456, true, (151711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 46, 91, 22, 88, 7, 72], ⟨179, true, (127221/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [51, 70, 24, 50, 14, 21, 71], ⟨578, true, (17973/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [61, 83, 87, 41, 44, 18, 39], ⟨46, true, (104039/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [62, 84, 88, 42, 20, 18, 16], ⟨56, true, (41927/100000)⟩⟩]
def state51 : List Endpoint := [⟨56, true, (41927/100000)⟩, ⟨46, true, (104039/500000)⟩, ⟨578, true, (17973/125000)⟩, ⟨179, true, (127221/1000000)⟩, ⟨456, true, (151711/1000000)⟩, ⟨478, true, (52449/500000)⟩, ⟨345, false, (543633/1000000)⟩, ⟨145, false, (521729/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [63, 85, 89, 43, 91, 15, 35], ⟨146, true, (270179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [64, 86, 90, 44, 41, 50, 6], ⟨467, true, (333/1600)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [65, 87, 91, 45, 41, 50, 80], ⟨469, true, (243933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [66, 88, 92, 46, 35, 34, 36], ⟨167, true, (64027/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [12, 3, 46, 92, 73, 71, 96], ⟨69, false, (71009/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [13, 4, 47, 93, 66, 65], ⟨169, false, (573937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [58, 4, 92, 94, 26, 28], ⟨36, true, (6239/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 5, 93, 95, 30, 41, 100], ⟨16, true, (31459/200000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (31459/200000)⟩, ⟨36, true, (6239/50000)⟩, ⟨169, false, (573937/1000000)⟩, ⟨69, false, (71009/100000)⟩, ⟨167, true, (64027/500000)⟩, ⟨469, true, (243933/1000000)⟩, ⟨467, true, (333/1600)⟩, ⟨146, true, (270179/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [60, 6, 94, 96, 24, 59], ⟨236, true, (136793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [61, 7, 95, 97, 17, 89], ⟨146, false, (42111/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 87, 90, 60, 30, 29, 33], ⟨37, true, (319797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 88, 91, 61, 12, 11, 3], ⟨67, true, (42609/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 89, 92, 62, 18, 20], ⟨347, false, (264311/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [73, 16, 43, 93, 29, 22, 57], ⟨237, true, (6366/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 87, 17, 10, 61, 18, 95], ⟨457, true, (9017/62500)⟩⟩, ⟨.polynomial 36, [8, 16, 103], ⟨34, true, (212929/500000)⟩⟩]
def state53 : List Endpoint := [⟨34, true, (212929/500000)⟩, ⟨457, true, (9017/62500)⟩, ⟨237, true, (6366/15625)⟩, ⟨347, false, (264311/500000)⟩, ⟨67, true, (42609/200000)⟩, ⟨37, true, (319797/1000000)⟩, ⟨146, false, (42111/100000)⟩, ⟨236, true, (136793/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨34, true, (212929/500000)⟩, ⟨457, true, (9017/62500)⟩, ⟨237, true, (6366/15625)⟩, ⟨347, false, (264311/500000)⟩, ⟨67, true, (42609/200000)⟩, ⟨37, true, (319797/1000000)⟩, ⟨146, false, (42111/100000)⟩, ⟨236, true, (136793/1000000)⟩, ⟨36, true, (6239/50000)⟩, ⟨69, false, (71009/100000)⟩, ⟨469, true, (243933/1000000)⟩, ⟨467, true, (333/1600)⟩, ⟨146, true, (270179/1000000)⟩, ⟨46, true, (104039/500000)⟩, ⟨578, true, (17973/125000)⟩, ⟨179, true, (127221/1000000)⟩, ⟨456, true, (151711/1000000)⟩, ⟨478, true, (52449/500000)⟩, ⟨345, false, (543633/1000000)⟩, ⟨145, false, (521729/1000000)⟩, ⟨134, false, (41931/62500)⟩, ⟨123, true, (394897/1000000)⟩, ⟨357, true, (89283/500000)⟩, ⟨148, false, (130323/250000)⟩, ⟨378, true, (169213/500000)⟩, ⟨25, true, (174729/500000)⟩, ⟨13, true, (225143/1000000)⟩, ⟨568, true, (145007/1000000)⟩, ⟨68, true, (807/6250)⟩, ⟨47, true, (3137/20000)⟩, ⟨79, true, (6597/62500)⟩, ⟨246, true, (83529/500000)⟩, ⟨479, true, (31779/250000)⟩, ⟨137, true, (191823/1000000)⟩, ⟨148, true, (133979/1000000)⟩, ⟨245, true, (54681/200000)⟩, ⟨136, true, (59853/500000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 37, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 68, [5, 76, 22], ⟨35, true, (591363/1000000)⟩⟩, ⟨.polynomial 86, [9, 29, 68], ⟨38, true, (3469/10000)⟩⟩, ⟨.polynomial 37, [7, 32, 67], ⟨39, true, (518349/1000000)⟩⟩, ⟨.polynomial 38, [32, 79, 4], ⟨45, true, (197061/500000)⟩⟩, ⟨.polynomial 69, [11, 35, 74], ⟨234, true, (396851/1000000)⟩⟩, ⟨.polynomial 39, [75, 41, 17], ⟨134, true, (96577/200000)⟩⟩, ⟨.polynomial 40, [76, 74, 17], ⟨347, true, (3153/8000)⟩⟩, ⟨.polynomial 41, [77, 73, 17], ⟨349, true, (429933/1000000)⟩⟩]
def state54 : List Endpoint := [⟨349, true, (429933/1000000)⟩, ⟨347, true, (3153/8000)⟩, ⟨134, true, (96577/200000)⟩, ⟨234, true, (396851/1000000)⟩, ⟨45, true, (197061/500000)⟩, ⟨39, true, (518349/1000000)⟩, ⟨38, true, (3469/10000)⟩, ⟨35, true, (591363/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 87, [30, 41, 67], ⟨135, true, (463389/1000000)⟩⟩, ⟨.polynomial 42, [42, 74, 24], ⟨139, true, (103011/250000)⟩⟩, ⟨.polynomial 44, [11, 72, 69], ⟨145, true, (10321/31250)⟩⟩, ⟨.polynomial 45, [73, 43, 26], ⟨149, true, (347337/1000000)⟩⟩, ⟨.polynomial 77, [91, 47, 37, 7, 58], ⟨24, true, (27243/125000)⟩⟩, ⟨.polynomial 72, [13, 81, 18, 83, 16], ⟨36, true, (65591/500000)⟩⟩, ⟨.polynomial 47, [9, 4, 35, 6, 34], ⟨239, true, (496797/1000000)⟩⟩, ⟨.polynomial 78, [10, 83, 17, 85, 18], ⟨236, true, (28299/200000)⟩⟩]
def state55 : List Endpoint := [⟨236, true, (28299/200000)⟩, ⟨239, true, (496797/1000000)⟩, ⟨36, true, (65591/500000)⟩, ⟨24, true, (27243/125000)⟩, ⟨149, true, (347337/1000000)⟩, ⟨145, true, (10321/31250)⟩, ⟨139, true, (103011/250000)⟩, ⟨135, true, (463389/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 92, [37, 82, 0, 6, 60], ⟨136, true, (631/5000)⟩⟩, ⟨.polynomial 49, [17, 81, 13, 86, 35], ⟨48, true, (5611/40000)⟩⟩, ⟨.polynomial 3, [13, 80, 91, 11, 38], ⟨247, true, (15217/50000)⟩⟩, ⟨.polynomial 51, [14, 7, 92, 11, 39], ⟨249, true, (477439/1000000)⟩⟩, ⟨.polynomial 79, [93, 36, 51, 9, 26], ⟨245, true, (70981/250000)⟩⟩, ⟨.polynomial 74, [94, 82, 52, 55, 27], ⟨248, true, (146881/1000000)⟩⟩, ⟨.polynomial 4, [16, 86, 91, 11, 45], ⟨345, true, (145069/1000000)⟩⟩, ⟨.polynomial 4, [17, 87, 92, 12, 41], ⟨148, true, (139107/1000000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (139107/1000000)⟩, ⟨345, true, (145069/1000000)⟩, ⟨248, true, (146881/1000000)⟩, ⟨245, true, (70981/250000)⟩, ⟨249, true, (477439/1000000)⟩, ⟨247, true, (15217/50000)⟩, ⟨48, true, (5611/40000)⟩, ⟨136, true, (631/5000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 80, [50, 12, 98, 18, 67], ⟨14, true, (89209/500000)⟩⟩, ⟨.polynomial 93, [58, 42, 49, 87, 28], ⟨178, true, (97603/1000000)⟩⟩, ⟨.polynomial 88, [47, 102, 59, 51, 28, 103, 79], ⟨127, true, (161609/1000000)⟩⟩, ⟨.polynomial 8, [21, 103, 89, 26, 20, 104, 77], ⟨137, true, (197911/1000000)⟩⟩, ⟨.polynomial 52, [21, 103, 93, 24, 20, 104, 81], ⟨479, true, (64627/500000)⟩⟩, ⟨.polynomial 55, [90, 31, 100, 22, 7, 97, 67], ⟨246, true, (21429/125000)⟩⟩, ⟨.polynomial 10, [55, 92, 102, 5, 106, 103, 49], ⟨27, true, (169749/1000000)⟩⟩, ⟨.polynomial 89, [36, 7, 55, 6, 29, 93, 51], ⟨78, true, (51099/250000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (51099/250000)⟩, ⟨27, true, (169749/1000000)⟩, ⟨246, true, (21429/125000)⟩, ⟨479, true, (64627/500000)⟩, ⟨137, true, (197911/1000000)⟩, ⟨127, true, (161609/1000000)⟩, ⟨178, true, (97603/1000000)⟩, ⟨14, true, (89209/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 81, [108, 20, 89, 7, 107, 94, 51], ⟨79, true, (22059/200000)⟩⟩, ⟨.polynomial 75, [59, 4, 107, 26, 30, 95, 76], ⟨47, true, (4129/25000)⟩⟩, ⟨.polynomial 15, [113, 61, 33, 105, 59, 101, 80], ⟨68, true, (33527/250000)⟩⟩, ⟨.polynomial 16, [29, 106, 108, 102, 56, 96, 82], ⟨168, true, (91747/500000)⟩⟩, ⟨.polynomial 58, [29, 107, 17, 103, 38, 97, 83], ⟨678, true, (19479/125000)⟩⟩, ⟨.polynomial 17, [14, 1, 26, 104, 28, 98, 57], ⟨568, true, (74847/500000)⟩⟩, ⟨.polynomial 18, [26, 105, 28, 99, 30, 2, 58], ⟨689, true, (44571/200000)⟩⟩, ⟨.polynomial 59, [80, 117, 60], ⟨13, true, (238897/1000000)⟩⟩]
def state58 : List Endpoint := [⟨13, true, (238897/1000000)⟩, ⟨689, true, (44571/200000)⟩, ⟨568, true, (74847/500000)⟩, ⟨678, true, (19479/125000)⟩, ⟨168, true, (91747/500000)⟩, ⟨68, true, (33527/250000)⟩, ⟨47, true, (4129/25000)⟩, ⟨79, true, (22059/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨13, true, (238897/1000000)⟩, ⟨689, true, (44571/200000)⟩, ⟨568, true, (74847/500000)⟩, ⟨678, true, (19479/125000)⟩, ⟨168, true, (91747/500000)⟩, ⟨68, true, (33527/250000)⟩, ⟨47, true, (4129/25000)⟩, ⟨79, true, (22059/200000)⟩, ⟨78, true, (51099/250000)⟩, ⟨27, true, (169749/1000000)⟩, ⟨246, true, (21429/125000)⟩, ⟨479, true, (64627/500000)⟩, ⟨137, true, (197911/1000000)⟩, ⟨127, true, (161609/1000000)⟩, ⟨178, true, (97603/1000000)⟩, ⟨148, true, (139107/1000000)⟩, ⟨345, true, (145069/1000000)⟩, ⟨248, true, (146881/1000000)⟩, ⟨245, true, (70981/250000)⟩, ⟨249, true, (477439/1000000)⟩, ⟨247, true, (15217/50000)⟩, ⟨48, true, (5611/40000)⟩, ⟨136, true, (631/5000)⟩, ⟨236, true, (28299/200000)⟩, ⟨239, true, (496797/1000000)⟩, ⟨36, true, (65591/500000)⟩, ⟨24, true, (27243/125000)⟩, ⟨145, true, (10321/31250)⟩, ⟨349, true, (429933/1000000)⟩, ⟨347, true, (3153/8000)⟩, ⟨457, true, (9017/62500)⟩, ⟨237, true, (6366/15625)⟩, ⟨347, false, (264311/500000)⟩, ⟨67, true, (42609/200000)⟩, ⟨69, false, (71009/100000)⟩, ⟨146, true, (270179/1000000)⟩, ⟨46, true, (104039/500000)⟩, ⟨578, true, (17973/125000)⟩, ⟨179, true, (127221/1000000)⟩, ⟨345, false, (543633/1000000)⟩, ⟨357, true, (89283/500000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 41, 42, 43, 44, 49, 52, 53, 54, 55, 58, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 82, [45, 9, 31], ⟨37, true, (328173/1000000)⟩⟩, ⟨.polynomial 19, [10, 81, 77], ⟨25, true, (355749/1000000)⟩⟩, ⟨.polynomial 20, [27, 38, 76], ⟨34, true, (21613/50000)⟩⟩, ⟨.polynomial 83, [2, 83, 43], ⟨35, true, (599739/1000000)⟩⟩, ⟨.polynomial 83, [61, 3, 84], ⟨357, false, (227661/500000)⟩⟩, ⟨.polynomial 60, [11, 85, 35], ⟨45, true, (6288/15625)⟩⟩, ⟨.polynomial 90, [86, 14, 43], ⟨58, true, (22059/50000)⟩⟩, ⟨.polynomial 61, [30, 17, 81], ⟨234, true, (405927/1000000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (405927/1000000)⟩, ⟨58, true, (22059/50000)⟩, ⟨45, true, (6288/15625)⟩, ⟨357, false, (227661/500000)⟩, ⟨35, true, (599739/1000000)⟩, ⟨34, true, (21613/50000)⟩, ⟨25, true, (355749/1000000)⟩, ⟨37, true, (328173/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 21, [84, 21, 71], ⟨125, true, (347609/1000000)⟩⟩, ⟨.polynomial 63, [83, 31, 44], ⟨134, true, (489379/1000000)⟩⟩, ⟨.polynomial 84, [50, 22, 73], ⟨135, true, (469477/1000000)⟩⟩, ⟨.polynomial 65, [83, 82, 14], ⟨378, true, (42729/125000)⟩⟩, ⟨.polynomial 66, [78, 23, 50], ⟨149, true, (13979/40000)⟩⟩, ⟨.polynomial 94, [13, 54], ⟨16, true, (41707/250000)⟩⟩, ⟨.polynomial 95, [2, 9], ⟨358, true, (189687/1000000)⟩⟩, ⟨.polynomial 26, [44, 54], ⟨357, true, (92341/500000)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (92341/500000)⟩, ⟨358, true, (189687/1000000)⟩, ⟨16, true, (41707/250000)⟩, ⟨149, true, (13979/40000)⟩, ⟨378, true, (42729/125000)⟩, ⟨135, true, (469477/1000000)⟩, ⟨134, true, (489379/1000000)⟩, ⟨125, true, (347609/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 27, [8], ⟨123, true, (405927/1000000)⟩⟩, ⟨.polynomial 28, [44], ⟨134, false, (20929/31250)⟩⟩, ⟨.polynomial 28, [8], ⟨145, false, (510621/1000000)⟩⟩, ⟨.polynomial 85, [8], ⟨345, false, (530523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 96, 100, 29, 41, 37, 88], ⟨478, true, (53317/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [77, 92, 26, 46, 15, 37, 89], ⟨456, true, (19391/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 52, 102, 28, 100, 9, 84], ⟨179, true, (7973/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [57, 82, 30, 56, 16, 25, 83], ⟨578, true, (73703/500000)⟩⟩]
def state61 : List Endpoint := [⟨578, true, (73703/500000)⟩, ⟨179, true, (7973/62500)⟩, ⟨456, true, (19391/125000)⟩, ⟨478, true, (53317/500000)⟩, ⟨345, false, (530523/1000000)⟩, ⟨145, false, (510621/1000000)⟩, ⟨134, false, (20929/31250)⟩, ⟨123, true, (405927/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [75, 98, 34, 47, 15, 13, 51], ⟨156, true, (368873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [74, 96, 100, 48, 51, 22, 46], ⟨46, true, (43919/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [75, 97, 101, 49, 24, 22, 19], ⟨56, true, (87199/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [76, 98, 102, 50, 104, 17, 42], ⟨146, true, (275489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [77, 99, 103, 51, 48, 57, 7], ⟨467, true, (210747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [78, 100, 104, 52, 48, 57, 93], ⟨469, true, (247791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [79, 101, 105, 53, 43, 42, 44], ⟨167, true, (132861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [13, 3, 53, 105, 86, 84, 109], ⟨69, false, (141973/200000)⟩⟩]
def state62 : List Endpoint := [⟨69, false, (141973/200000)⟩, ⟨167, true, (132861/1000000)⟩, ⟨469, true, (247791/1000000)⟩, ⟨467, true, (210747/1000000)⟩, ⟨146, true, (275489/1000000)⟩, ⟨56, true, (87199/200000)⟩, ⟨46, true, (43919/200000)⟩, ⟨156, true, (368873/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [14, 4, 54, 106, 79, 78], ⟨169, false, (4581/8000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [65, 4, 105, 107, 30, 32], ⟨36, true, (66891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [66, 5, 106, 108, 26, 65], ⟨236, true, (35773/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [67, 6, 107, 109, 17, 101], ⟨146, false, (208859/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 99, 102, 66, 33, 32, 36], ⟨37, true, (67967/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 100, 103, 67, 11, 10, 23], ⟨67, true, (112731/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 101, 104, 68, 18, 20], ⟨347, false, (522397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [20, 102, 105, 69, 106, 85], ⟨479, false, (348981/1000000)⟩⟩]
def state63 : List Endpoint := [⟨479, false, (348981/1000000)⟩, ⟨347, false, (522397/1000000)⟩, ⟨67, true, (112731/500000)⟩, ⟨37, true, (67967/200000)⟩, ⟨146, false, (208859/500000)⟩, ⟨236, true, (35773/250000)⟩, ⟨36, true, (66891/500000)⟩, ⟨169, false, (4581/8000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨479, false, (348981/1000000)⟩, ⟨347, false, (522397/1000000)⟩, ⟨67, true, (112731/500000)⟩, ⟨37, true, (67967/200000)⟩, ⟨146, false, (208859/500000)⟩, ⟨236, true, (35773/250000)⟩, ⟨36, true, (66891/500000)⟩, ⟨169, false, (4581/8000)⟩, ⟨69, false, (141973/200000)⟩, ⟨167, true, (132861/1000000)⟩, ⟨469, true, (247791/1000000)⟩, ⟨467, true, (210747/1000000)⟩, ⟨146, true, (275489/1000000)⟩, ⟨46, true, (43919/200000)⟩, ⟨156, true, (368873/1000000)⟩, ⟨578, true, (73703/500000)⟩, ⟨179, true, (7973/62500)⟩, ⟨456, true, (19391/125000)⟩, ⟨478, true, (53317/500000)⟩, ⟨345, false, (530523/1000000)⟩, ⟨145, false, (510621/1000000)⟩, ⟨134, false, (20929/31250)⟩, ⟨123, true, (405927/1000000)⟩, ⟨357, true, (92341/500000)⟩, ⟨358, true, (189687/1000000)⟩, ⟨378, true, (42729/125000)⟩, ⟨125, true, (347609/1000000)⟩, ⟨234, true, (405927/1000000)⟩, ⟨25, true, (355749/1000000)⟩, ⟨13, true, (238897/1000000)⟩, ⟨689, true, (44571/200000)⟩, ⟨168, true, (91747/500000)⟩, ⟨68, true, (33527/250000)⟩, ⟨47, true, (4129/25000)⟩, ⟨79, true, (22059/200000)⟩, ⟨246, true, (21429/125000)⟩, ⟨479, true, (64627/500000)⟩, ⟨137, true, (197911/1000000)⟩, ⟨148, true, (139107/1000000)⟩, ⟨245, true, (70981/250000)⟩, ⟨136, true, (631/5000)⟩, ⟨239, true, (496797/1000000)⟩, ⟨145, true, (10321/31250)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 32, 38, 40, 41, 44, 45, 46, 47, 50, 51, 52, 55, 58, 62, 64, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 16, 36, 68, 27, 22, 41], ⟨237, true, (420609/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 62, 17, 10, 43, 18, 70], ⟨457, true, (4543/31250)⟩⟩, ⟨.polynomial 36, [8, 15, 78], ⟨34, true, (446377/1000000)⟩⟩, ⟨.polynomial 68, [6, 85, 26], ⟨35, true, (617517/1000000)⟩⟩, ⟨.polynomial 86, [10, 36, 77], ⟨38, true, (36089/100000)⟩⟩, ⟨.polynomial 37, [8, 39, 76], ⟨39, true, (54313/100000)⟩⟩, ⟨.polynomial 38, [39, 88, 4], ⟨45, true, (25221/62500)⟩⟩, ⟨.polynomial 69, [12, 42, 83], ⟨234, true, (101881/250000)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (101881/250000)⟩, ⟨45, true, (25221/62500)⟩, ⟨39, true, (54313/100000)⟩, ⟨38, true, (36089/100000)⟩, ⟨35, true, (617517/1000000)⟩, ⟨34, true, (446377/1000000)⟩, ⟨457, true, (4543/31250)⟩, ⟨237, true, (420609/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [84, 48, 20], ⟨134, true, (494689/1000000)⟩⟩, ⟨.polynomial 40, [85, 83, 20], ⟨347, true, (396747/1000000)⟩⟩, ⟨.polynomial 41, [86, 82, 20], ⟨349, true, (433791/1000000)⟩⟩, ⟨.polynomial 87, [34, 48, 76], ⟨135, true, (475593/1000000)⟩⟩, ⟨.polynomial 42, [49, 83, 28], ⟨139, true, (418479/1000000)⟩⟩, ⟨.polynomial 44, [11, 81, 78], ⟨145, true, (20711/62500)⟩⟩, ⟨.polynomial 45, [82, 50, 30], ⟨149, true, (174911/500000)⟩⟩, ⟨.polynomial 77, [99, 54, 43, 7, 67], ⟨24, true, (227601/1000000)⟩⟩]
def state65 : List Endpoint := [⟨24, true, (227601/1000000)⟩, ⟨149, true, (174911/500000)⟩, ⟨145, true, (20711/62500)⟩, ⟨139, true, (418479/1000000)⟩, ⟨135, true, (475593/1000000)⟩, ⟨349, true, (433791/1000000)⟩, ⟨347, true, (396747/1000000)⟩, ⟨134, true, (494689/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 72, [13, 90, 19, 92, 17], ⟨36, true, (27993/200000)⟩⟩, ⟨.polynomial 47, [9, 4, 39, 6, 38], ⟨239, true, (129391/250000)⟩⟩, ⟨.polynomial 78, [10, 92, 17, 94, 19], ⟨236, true, (36857/250000)⟩⟩, ⟨.polynomial 92, [41, 91, 0, 6, 69], ⟨136, true, (132069/1000000)⟩⟩, ⟨.polynomial 49, [17, 90, 13, 95, 39], ⟨48, true, (37247/250000)⟩⟩, ⟨.polynomial 3, [13, 89, 100, 11, 42], ⟨247, true, (61603/200000)⟩⟩, ⟨.polynomial 51, [14, 7, 101, 11, 43], ⟨249, true, (121941/250000)⟩⟩, ⟨.polynomial 79, [102, 40, 58, 9, 27], ⟨245, true, (293613/1000000)⟩⟩]
def state66 : List Endpoint := [⟨245, true, (293613/1000000)⟩, ⟨249, true, (121941/250000)⟩, ⟨247, true, (61603/200000)⟩, ⟨48, true, (37247/250000)⟩, ⟨136, true, (132069/1000000)⟩, ⟨236, true, (36857/250000)⟩, ⟨239, true, (129391/250000)⟩, ⟨36, true, (27993/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [103, 91, 59, 62, 28], ⟨248, true, (151581/1000000)⟩⟩, ⟨.polynomial 4, [16, 95, 100, 11, 44], ⟨148, true, (18101/125000)⟩⟩, ⟨.polynomial 96, [22, 96, 19, 50, 80], ⟨345, true, (38213/250000)⟩⟩, ⟨.polynomial 80, [56, 12, 107, 18, 76], ⟨14, true, (187793/1000000)⟩⟩, ⟨.polynomial 97, [57, 92, 108, 16, 77], ⟨15, true, (963/10000)⟩⟩, ⟨.polynomial 98, [46, 60, 96, 43, 33], ⟨568, true, (150269/1000000)⟩⟩, ⟨.polynomial 93, [67, 48, 55, 98, 31], ⟨178, true, (101253/1000000)⟩⟩, ⟨.polynomial 99, [20, 94, 102, 100, 31], ⟨359, true, (4387/31250)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (4387/31250)⟩, ⟨178, true, (101253/1000000)⟩, ⟨568, true, (150269/1000000)⟩, ⟨15, true, (963/10000)⟩, ⟨14, true, (187793/1000000)⟩, ⟨345, true, (38213/250000)⟩, ⟨148, true, (18101/125000)⟩, ⟨248, true, (151581/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 100, [24, 3, 23, 60, 54, 25, 91], ⟨124, true, (86489/200000)⟩⟩, ⟨.polynomial 88, [55, 115, 70, 61, 32, 4, 92], ⟨127, true, (16961/100000)⟩⟩, ⟨.polynomial 8, [25, 116, 102, 30, 24, 5, 90], ⟨137, true, (102639/500000)⟩⟩, ⟨.polynomial 52, [25, 116, 106, 28, 24, 117, 94], ⟨479, true, (6547/50000)⟩⟩, ⟨.polynomial 55, [103, 35, 113, 26, 11, 110, 80], ⟨246, true, (175139/1000000)⟩⟩, ⟨.polynomial 10, [65, 105, 115, 9, 119, 4, 57], ⟨27, true, (177757/1000000)⟩⟩, ⟨.polynomial 89, [41, 12, 63, 10, 33, 106, 59], ⟨78, true, (219443/1000000)⟩⟩, ⟨.polynomial 81, [121, 24, 102, 11, 120, 107, 59], ⟨79, true, (57427/500000)⟩⟩]
def state68 : List Endpoint := [⟨79, true, (57427/500000)⟩, ⟨78, true, (219443/1000000)⟩, ⟨27, true, (177757/1000000)⟩, ⟨246, true, (175139/1000000)⟩, ⟨479, true, (6547/50000)⟩, ⟨137, true, (102639/500000)⟩, ⟨127, true, (16961/100000)⟩, ⟨124, true, (86489/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨79, true, (57427/500000)⟩, ⟨78, true, (219443/1000000)⟩, ⟨27, true, (177757/1000000)⟩, ⟨246, true, (175139/1000000)⟩, ⟨479, true, (6547/50000)⟩, ⟨137, true, (102639/500000)⟩, ⟨127, true, (16961/100000)⟩, ⟨124, true, (86489/200000)⟩, ⟨359, true, (4387/31250)⟩, ⟨178, true, (101253/1000000)⟩, ⟨568, true, (150269/1000000)⟩, ⟨345, true, (38213/250000)⟩, ⟨148, true, (18101/125000)⟩, ⟨248, true, (151581/1000000)⟩, ⟨245, true, (293613/1000000)⟩, ⟨249, true, (121941/250000)⟩, ⟨247, true, (61603/200000)⟩, ⟨48, true, (37247/250000)⟩, ⟨136, true, (132069/1000000)⟩, ⟨236, true, (36857/250000)⟩, ⟨239, true, (129391/250000)⟩, ⟨36, true, (27993/200000)⟩, ⟨24, true, (227601/1000000)⟩, ⟨149, true, (174911/500000)⟩, ⟨145, true, (20711/62500)⟩, ⟨139, true, (418479/1000000)⟩, ⟨135, true, (475593/1000000)⟩, ⟨349, true, (433791/1000000)⟩, ⟨347, true, (396747/1000000)⟩, ⟨39, true, (54313/100000)⟩, ⟨35, true, (617517/1000000)⟩, ⟨457, true, (4543/31250)⟩, ⟨237, true, (420609/1000000)⟩, ⟨347, false, (522397/1000000)⟩, ⟨67, true, (112731/500000)⟩, ⟨146, false, (208859/500000)⟩, ⟨69, false, (141973/200000)⟩, ⟨146, true, (275489/1000000)⟩, ⟨46, true, (43919/200000)⟩, ⟨578, true, (73703/500000)⟩, ⟨179, true, (7973/62500)⟩, ⟨456, true, (19391/125000)⟩, ⟨345, false, (530523/1000000)⟩, ⟨134, false, (20929/31250)⟩, ⟨123, true, (405927/1000000)⟩, ⟨357, true, (92341/500000)⟩, ⟨125, true, (347609/1000000)⟩, ⟨25, true, (355749/1000000)⟩, ⟨13, true, (238897/1000000)⟩, ⟨689, true, (44571/200000)⟩, ⟨36, false, (308611/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 36, 38, 39, 41, 42, 44, 48, 52, 53, 55, 56, 57, 59, 61, 62, 63, 66, 68, 69, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 101, [26, 3, 46, 82, 44, 41, 35], ⟨235, true, (53443/125000)⟩⟩, ⟨.polynomial 75, [49, 5, 86, 29, 30, 75, 57], ⟨47, true, (86007/500000)⟩⟩, ⟨.polynomial 102, [50, 72, 27, 88, 87, 47, 66], ⟨157, true, (46651/500000)⟩⟩, ⟨.polynomial 103, [2, 88, 50, 28, 57, 55, 69], ⟨129, true, (144477/1000000)⟩⟩, ⟨.polynomial 15, [92, 14, 34, 87, 51, 83, 63], ⟨68, true, (27753/200000)⟩⟩, ⟨.polynomial 58, [33, 88, 21, 84, 37, 78, 65], ⟨678, true, (158577/1000000)⟩⟩, ⟨.polynomial 104, [50, 55, 31, 89, 2, 85, 63], ⟨168, true, (47417/250000)⟩⟩, ⟨.polynomial 17, [18, 0, 31, 86, 33, 80, 50], ⟨568, true, (31069/200000)⟩⟩]
def state69 : List Endpoint := [⟨568, true, (31069/200000)⟩, ⟨168, true, (47417/250000)⟩, ⟨678, true, (158577/1000000)⟩, ⟨68, true, (27753/200000)⟩, ⟨129, true, (144477/1000000)⟩, ⟨157, true, (46651/500000)⟩, ⟨47, true, (86007/500000)⟩, ⟨235, true, (53443/125000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 18, [31, 87, 33, 81, 35, 1, 51], ⟨689, true, (114769/500000)⟩⟩, ⟨.polynomial 59, [63, 96, 53], ⟨13, true, (249927/1000000)⟩⟩, ⟨.polynomial 82, [64, 12, 42], ⟨37, true, (174683/500000)⟩⟩, ⟨.polynomial 19, [13, 97, 95], ⟨25, true, (363757/1000000)⟩⟩, ⟨.polynomial 20, [33, 50, 94], ⟨34, true, (5657/12500)⟩⟩, ⟨.polynomial 83, [2, 99, 58], ⟨35, true, (78381/125000)⟩⟩, ⟨.polynomial 83, [80, 3, 100], ⟨357, false, (434129/1000000)⟩⟩, ⟨.polynomial 60, [13, 101, 46], ⟨45, true, (41039/100000)⟩⟩]
def state70 : List Endpoint := [⟨45, true, (41039/100000)⟩, ⟨357, false, (434129/1000000)⟩, ⟨35, true, (78381/125000)⟩, ⟨34, true, (5657/12500)⟩, ⟨25, true, (363757/1000000)⟩, ⟨37, true, (174683/500000)⟩, ⟨13, true, (249927/1000000)⟩, ⟨689, true, (114769/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 90, [102, 17, 55], ⟨58, true, (459849/1000000)⟩⟩, ⟨.polynomial 61, [36, 20, 99], ⟨234, true, (415567/1000000)⟩⟩, ⟨.polynomial 21, [102, 24, 15], ⟨125, true, (44489/125000)⟩⟩, ⟨.polynomial 63, [101, 37, 56], ⟨134, true, (250279/500000)⟩⟩, ⟨.polynomial 84, [65, 25, 17], ⟨135, true, (241631/500000)⟩⟩, ⟨.polynomial 24, [26, 98, 61], ⟨139, true, (212923/500000)⟩⟩, ⟨.polynomial 65, [102, 101, 16], ⟨378, true, (344577/1000000)⟩⟩, ⟨.polynomial 105, [54, 97, 20], ⟨145, true, (165839/500000)⟩⟩]
def state71 : List Endpoint := [⟨145, true, (165839/500000)⟩, ⟨378, true, (344577/1000000)⟩, ⟨139, true, (212923/500000)⟩, ⟨135, true, (241631/500000)⟩, ⟨134, true, (250279/500000)⟩, ⟨125, true, (44489/125000)⟩, ⟨234, true, (415567/1000000)⟩, ⟨58, true, (459849/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 94, [14, 74], ⟨16, true, (17453/100000)⟩⟩, ⟨.polynomial 95, [2, 10], ⟨358, true, (198349/1000000)⟩⟩, ⟨.polynomial 26, [54, 68], ⟨357, true, (38199/200000)⟩⟩, ⟨.polynomial 27, [9], ⟨123, true, (415567/1000000)⟩⟩, ⟨.polynomial 28, [4], ⟨134, false, (334161/500000)⟩⟩, ⟨.polynomial 28, [9], ⟨145, false, (249721/500000)⟩⟩, ⟨.polynomial 85, [9], ⟨345, false, (258369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [98, 115, 117, 33, 48, 44, 107], ⟨478, true, (108441/1000000)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (108441/1000000)⟩, ⟨345, false, (258369/500000)⟩, ⟨145, false, (249721/500000)⟩, ⟨134, false, (334161/500000)⟩, ⟨123, true, (415567/1000000)⟩, ⟨357, true, (38199/200000)⟩, ⟨358, true, (198349/1000000)⟩, ⟨16, true, (17453/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [98, 5, 118, 21, 117, 10, 103], ⟨179, true, (32079/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [98, 112, 28, 54, 17, 44, 109], ⟨456, true, (19839/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [70, 102, 34, 68, 17, 26, 103], ⟨578, true, (37787/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [95, 117, 38, 54, 16, 14, 11], ⟨156, true, (187659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [94, 115, 119, 55, 58, 23, 53], ⟨46, true, (57749/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [95, 116, 120, 56, 25, 23, 20], ⟨56, true, (22647/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [96, 117, 121, 57, 45, 18, 50], ⟨146, true, (56573/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [97, 118, 122, 58, 55, 67, 7], ⟨467, true, (213129/1000000)⟩⟩]
def state73 : List Endpoint := [⟨467, true, (213129/1000000)⟩, ⟨146, true, (56573/200000)⟩, ⟨56, true, (22647/50000)⟩, ⟨46, true, (57749/250000)⟩, ⟨156, true, (187659/500000)⟩, ⟨578, true, (37787/250000)⟩, ⟨456, true, (19839/125000)⟩, ⟨179, true, (32079/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨467, true, (213129/1000000)⟩, ⟨146, true, (56573/200000)⟩, ⟨56, true, (22647/50000)⟩, ⟨46, true, (57749/250000)⟩, ⟨156, true, (187659/500000)⟩, ⟨578, true, (37787/250000)⟩, ⟨456, true, (19839/125000)⟩, ⟨179, true, (32079/250000)⟩, ⟨478, true, (108441/1000000)⟩, ⟨345, false, (258369/500000)⟩, ⟨145, false, (249721/500000)⟩, ⟨134, false, (334161/500000)⟩, ⟨123, true, (415567/1000000)⟩, ⟨357, true, (38199/200000)⟩, ⟨358, true, (198349/1000000)⟩, ⟨16, true, (17453/100000)⟩, ⟨145, true, (165839/500000)⟩, ⟨378, true, (344577/1000000)⟩, ⟨125, true, (44489/125000)⟩, ⟨234, true, (415567/1000000)⟩, ⟨35, true, (78381/125000)⟩, ⟨34, true, (5657/12500)⟩, ⟨25, true, (363757/1000000)⟩, ⟨37, true, (174683/500000)⟩, ⟨13, true, (249927/1000000)⟩, ⟨689, true, (114769/500000)⟩, ⟨168, true, (47417/250000)⟩, ⟨157, true, (46651/500000)⟩, ⟨47, true, (86007/500000)⟩, ⟨79, true, (57427/500000)⟩, ⟨246, true, (175139/1000000)⟩, ⟨479, true, (6547/50000)⟩, ⟨137, true, (102639/500000)⟩, ⟨127, true, (16961/100000)⟩, ⟨124, true, (86489/200000)⟩, ⟨359, true, (4387/31250)⟩, ⟨178, true, (101253/1000000)⟩, ⟨148, true, (18101/125000)⟩, ⟨245, true, (293613/1000000)⟩, ⟨249, true, (121941/250000)⟩, ⟨136, true, (132069/1000000)⟩, ⟨236, true, (36857/250000)⟩, ⟨239, true, (129391/250000)⟩, ⟨349, true, (433791/1000000)⟩, ⟨457, true, (4543/31250)⟩, ⟨237, true, (420609/1000000)⟩, ⟨347, false, (522397/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 26, 27, 28, 29, 30, 31, 33, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 52, 54, 55, 58, 59, 60, 67, 71, 72, 73, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [54, 72, 76, 41, 39, 43, 65], ⟨469, true, (125417/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [55, 73, 77, 42, 34, 33, 37], ⟨167, true, (69121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [13, 3, 42, 77, 61, 59, 80], ⟨69, false, (88699/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [14, 4, 43, 78, 55, 54], ⟨169, false, (571373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [50, 4, 77, 79, 25, 27], ⟨36, true, (142763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [51, 5, 78, 80, 24, 50], ⟨236, true, (7443/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [52, 6, 79, 81, 17, 73], ⟨146, false, (413809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 34, 74, 51, 28, 27, 31], ⟨37, true, (89501/250000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (89501/250000)⟩, ⟨146, false, (413809/1000000)⟩, ⟨236, true, (7443/50000)⟩, ⟨36, true, (142763/1000000)⟩, ⟨169, false, (571373/1000000)⟩, ⟨69, false, (88699/125000)⟩, ⟨167, true, (69121/500000)⟩, ⟨469, true, (125417/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 35, 75, 52, 11, 10, 23], ⟨67, true, (5923/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 36, 76, 53, 18, 20], ⟨347, false, (103049/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [61, 17, 41, 77, 29, 22, 52], ⟨237, true, (432047/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 73, 18, 9, 27, 17, 79], ⟨457, true, (29321/200000)⟩⟩, ⟨.polynomial 36, [7, 15, 87], ⟨34, true, (466759/1000000)⟩⟩, ⟨.polynomial 68, [5, 92, 26], ⟨35, true, (641999/1000000)⟩⟩, ⟨.polynomial 37, [6, 43, 84], ⟨39, true, (282929/500000)⟩⟩, ⟨.polynomial 38, [43, 94, 3], ⟨45, true, (411619/1000000)⟩⟩]
def state75 : List Endpoint := [⟨45, true, (411619/1000000)⟩, ⟨39, true, (282929/500000)⟩, ⟨35, true, (641999/1000000)⟩, ⟨34, true, (466759/1000000)⟩, ⟨457, true, (29321/200000)⟩, ⟨237, true, (432047/1000000)⟩, ⟨347, false, (103049/200000)⟩, ⟨67, true, (5923/25000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 69, [10, 46, 91], ⟨234, true, (416999/1000000)⟩⟩, ⟨.polynomial 39, [92, 57, 18], ⟨134, true, (253967/500000)⟩⟩, ⟨.polynomial 40, [93, 91, 18], ⟨347, true, (399129/1000000)⟩⟩, ⟨.polynomial 41, [94, 90, 18], ⟨349, true, (218417/500000)⟩⟩, ⟨.polynomial 87, [33, 52, 47], ⟨135, true, (19583/40000)⟩⟩, ⟨.polynomial 42, [53, 91, 28], ⟨139, true, (213297/500000)⟩⟩, ⟨.polynomial 44, [10, 89, 49], ⟨145, true, (332907/1000000)⟩⟩, ⟨.polynomial 45, [90, 54, 30], ⟨149, true, (5504/15625)⟩⟩]
def state76 : List Endpoint := [⟨149, true, (5504/15625)⟩, ⟨145, true, (332907/1000000)⟩, ⟨139, true, (213297/500000)⟩, ⟨135, true, (19583/40000)⟩, ⟨349, true, (218417/500000)⟩, ⟨347, true, (399129/1000000)⟩, ⟨134, true, (253967/500000)⟩, ⟨234, true, (416999/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 77, [105, 62, 46, 7, 79], ⟨24, true, (237709/1000000)⟩⟩, ⟨.polynomial 72, [12, 98, 17, 100, 15], ⟨36, true, (74433/500000)⟩⟩, ⟨.polynomial 47, [9, 4, 38, 6, 37], ⟨239, true, (537799/1000000)⟩⟩, ⟨.polynomial 78, [10, 100, 16, 102, 17], ⟨236, true, (153249/1000000)⟩⟩, ⟨.polynomial 92, [40, 99, 0, 6, 81], ⟨136, true, (69073/500000)⟩⟩, ⟨.polynomial 49, [16, 98, 13, 103, 38], ⟨48, true, (79043/500000)⟩⟩, ⟨.polynomial 3, [13, 97, 64, 11, 41], ⟨247, true, (4942/15625)⟩⟩, ⟨.polynomial 51, [14, 7, 65, 11, 42], ⟨249, true, (31403/62500)⟩⟩]
def state77 : List Endpoint := [⟨249, true, (31403/62500)⟩, ⟨247, true, (4942/15625)⟩, ⟨48, true, (79043/500000)⟩, ⟨136, true, (69073/500000)⟩, ⟨236, true, (153249/1000000)⟩, ⟨239, true, (537799/1000000)⟩, ⟨36, true, (74433/500000)⟩, ⟨24, true, (237709/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨249, true, (31403/62500)⟩, ⟨247, true, (4942/15625)⟩, ⟨48, true, (79043/500000)⟩, ⟨136, true, (69073/500000)⟩, ⟨236, true, (153249/1000000)⟩, ⟨239, true, (537799/1000000)⟩, ⟨36, true, (74433/500000)⟩, ⟨24, true, (237709/1000000)⟩, ⟨149, true, (5504/15625)⟩, ⟨145, true, (332907/1000000)⟩, ⟨139, true, (213297/500000)⟩, ⟨135, true, (19583/40000)⟩, ⟨349, true, (218417/500000)⟩, ⟨347, true, (399129/1000000)⟩, ⟨134, true, (253967/500000)⟩, ⟨234, true, (416999/1000000)⟩, ⟨45, true, (411619/1000000)⟩, ⟨39, true, (282929/500000)⟩, ⟨35, true, (641999/1000000)⟩, ⟨457, true, (29321/200000)⟩, ⟨237, true, (432047/1000000)⟩, ⟨347, false, (103049/200000)⟩, ⟨67, true, (5923/25000)⟩, ⟨146, false, (413809/1000000)⟩, ⟨69, false, (88699/125000)⟩, ⟨146, true, (56573/200000)⟩, ⟨46, true, (57749/250000)⟩, ⟨156, true, (187659/500000)⟩, ⟨578, true, (37787/250000)⟩, ⟨456, true, (19839/125000)⟩, ⟨179, true, (32079/250000)⟩, ⟨478, true, (108441/1000000)⟩, ⟨345, false, (258369/500000)⟩, ⟨145, false, (249721/500000)⟩, ⟨134, false, (334161/500000)⟩, ⟨123, true, (415567/1000000)⟩, ⟨357, true, (38199/200000)⟩, ⟨358, true, (198349/1000000)⟩, ⟨378, true, (344577/1000000)⟩, ⟨125, true, (44489/125000)⟩, ⟨25, true, (363757/1000000)⟩, ⟨13, true, (249927/1000000)⟩, ⟨689, true, (114769/500000)⟩, ⟨168, true, (47417/250000)⟩, ⟨246, true, (175139/1000000)⟩, ⟨137, true, (102639/500000)⟩, ⟨124, true, (86489/200000)⟩, ⟨359, true, (4387/31250)⟩, ⟨148, true, (18101/125000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 29, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 54, 56, 57, 58, 62, 64, 66, 67, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 74, [46, 66, 44, 48, 23], ⟨248, true, (39619/250000)⟩⟩, ⟨.polynomial 4, [15, 70, 75, 10, 33], ⟨148, true, (15133/100000)⟩⟩, ⟨.polynomial 106, [76, 70, 14, 71, 34], ⟨489, true, (23839/250000)⟩⟩, ⟨.polynomial 96, [21, 72, 19, 40, 61], ⟨345, true, (161267/1000000)⟩⟩, ⟨.polynomial 80, [45, 12, 82, 18, 58], ⟨14, true, (49013/250000)⟩⟩, ⟨.polynomial 97, [46, 70, 83, 16, 59], ⟨15, true, (12459/125000)⟩⟩, ⟨.polynomial 98, [35, 49, 72, 33, 29], ⟨568, true, (78547/500000)⟩⟩, ⟨.polynomial 93, [52, 38, 45, 74, 28], ⟨178, true, (52699/500000)⟩⟩]
def state78 : List Endpoint := [⟨178, true, (52699/500000)⟩, ⟨568, true, (78547/500000)⟩, ⟨15, true, (12459/125000)⟩, ⟨14, true, (49013/250000)⟩, ⟨345, true, (161267/1000000)⟩, ⟨489, true, (23839/250000)⟩, ⟨148, true, (15133/100000)⟩, ⟨248, true, (39619/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 107, [25, 73, 86, 55, 62], ⟨59, true, (95189/1000000)⟩⟩, ⟨.polynomial 100, [24, 3, 23, 49, 44, 25, 71], ⟨124, true, (453377/1000000)⟩⟩, ⟨.polynomial 88, [45, 89, 55, 50, 30, 4, 72], ⟨127, true, (178417/1000000)⟩⟩, ⟨.polynomial 8, [25, 90, 78, 29, 24, 5, 70], ⟨137, true, (106323/500000)⟩⟩, ⟨.polynomial 52, [25, 3, 82, 28, 24, 91, 74], ⟨479, true, (13337/100000)⟩⟩, ⟨.polynomial 55, [79, 33, 89, 26, 12, 86, 62], ⟨246, true, (44721/250000)⟩⟩, ⟨.polynomial 10, [54, 81, 91, 9, 93, 4, 47], ⟨27, true, (188663/1000000)⟩⟩, ⟨.polynomial 81, [94, 23, 79, 10, 6, 82, 48], ⟨79, true, (7489/62500)⟩⟩]
def state79 : List Endpoint := [⟨79, true, (7489/62500)⟩, ⟨27, true, (188663/1000000)⟩, ⟨246, true, (44721/250000)⟩, ⟨479, true, (13337/100000)⟩, ⟨137, true, (106323/500000)⟩, ⟨127, true, (178417/1000000)⟩, ⟨124, true, (453377/1000000)⟩, ⟨59, true, (95189/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 101, [27, 2, 55, 91, 51, 45, 39], ⟨235, true, (451011/1000000)⟩⟩, ⟨.polynomial 75, [58, 4, 95, 30, 34, 84, 71], ⟨47, true, (178371/1000000)⟩⟩, ⟨.polynomial 102, [59, 82, 28, 97, 96, 54, 78], ⟨157, true, (96123/1000000)⟩⟩, ⟨.polynomial 103, [2, 97, 59, 29, 71, 69, 81], ⟨129, true, (154159/1000000)⟩⟩, ⟨.polynomial 15, [101, 13, 38, 96, 60, 92, 77], ⟨68, true, (143621/1000000)⟩⟩, ⟨.polynomial 104, [56, 63, 31, 97, 1, 93, 76], ⟨168, true, (198407/1000000)⟩⟩, ⟨.polynomial 18, [30, 94, 32, 88, 34, 0, 56], ⟨689, true, (14879/62500)⟩⟩, ⟨.polynomial 108, [75, 85, 6], ⟨25, false, (168621/250000)⟩⟩]
def state80 : List Endpoint := [⟨25, false, (168621/250000)⟩, ⟨689, true, (14879/62500)⟩, ⟨168, true, (198407/1000000)⟩, ⟨68, true, (143621/1000000)⟩, ⟨129, true, (154159/1000000)⟩, ⟨157, true, (96123/1000000)⟩, ⟨47, true, (178371/1000000)⟩, ⟨235, true, (451011/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨25, false, (168621/250000)⟩, ⟨689, true, (14879/62500)⟩, ⟨168, true, (198407/1000000)⟩, ⟨68, true, (143621/1000000)⟩, ⟨157, true, (96123/1000000)⟩, ⟨47, true, (178371/1000000)⟩, ⟨79, true, (7489/62500)⟩, ⟨27, true, (188663/1000000)⟩, ⟨246, true, (44721/250000)⟩, ⟨479, true, (13337/100000)⟩, ⟨137, true, (106323/500000)⟩, ⟨127, true, (178417/1000000)⟩, ⟨124, true, (453377/1000000)⟩, ⟨59, true, (95189/1000000)⟩, ⟨178, true, (52699/500000)⟩, ⟨345, true, (161267/1000000)⟩, ⟨489, true, (23839/250000)⟩, ⟨148, true, (15133/100000)⟩, ⟨248, true, (39619/250000)⟩, ⟨249, true, (31403/62500)⟩, ⟨247, true, (4942/15625)⟩, ⟨48, true, (79043/500000)⟩, ⟨136, true, (69073/500000)⟩, ⟨236, true, (153249/1000000)⟩, ⟨239, true, (537799/1000000)⟩, ⟨36, true, (74433/500000)⟩, ⟨24, true, (237709/1000000)⟩, ⟨349, true, (218417/500000)⟩, ⟨347, true, (399129/1000000)⟩, ⟨457, true, (29321/200000)⟩, ⟨237, true, (432047/1000000)⟩, ⟨347, false, (103049/200000)⟩, ⟨67, true, (5923/25000)⟩, ⟨69, false, (88699/125000)⟩, ⟨146, true, (56573/200000)⟩, ⟨46, true, (57749/250000)⟩, ⟨578, true, (37787/250000)⟩, ⟨179, true, (32079/250000)⟩, ⟨345, false, (258369/500000)⟩, ⟨123, true, (415567/1000000)⟩, ⟨357, true, (38199/200000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 43, 44, 45, 46, 48, 49, 50, 52, 54, 56, 59, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 59, [44, 71, 39], ⟨13, true, (259567/1000000)⟩⟩, ⟨.polynomial 82, [45, 8, 31], ⟨37, true, (37171/100000)⟩⟩, ⟨.polynomial 19, [9, 72, 70], ⟨25, true, (374663/1000000)⟩⟩, ⟨.polynomial 20, [28, 38, 69], ⟨34, true, (236431/500000)⟩⟩, ⟨.polynomial 83, [2, 74, 44], ⟨35, true, (131141/200000)⟩⟩, ⟨.polynomial 60, [10, 75, 34], ⟨45, true, (52247/125000)⟩⟩, ⟨.polynomial 61, [29, 14, 72], ⟨234, true, (425133/1000000)⟩⟩, ⟨.polynomial 21, [75, 18, 11], ⟨125, true, (18377/50000)⟩⟩]
def state81 : List Endpoint := [⟨125, true, (18377/50000)⟩, ⟨234, true, (425133/1000000)⟩, ⟨45, true, (52247/125000)⟩, ⟨35, true, (131141/200000)⟩, ⟨34, true, (236431/500000)⟩, ⟨25, true, (374663/1000000)⟩, ⟨37, true, (37171/100000)⟩, ⟨13, true, (259567/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 63, [74, 30, 42], ⟨134, true, (514011/1000000)⟩⟩, ⟨.polynomial 84, [49, 19, 13], ⟨135, true, (124941/250000)⟩⟩, ⟨.polynomial 24, [20, 71, 47], ⟨139, true, (216981/500000)⟩⟩, ⟨.polynomial 105, [40, 69, 15], ⟨145, true, (20983/62500)⟩⟩, ⟨.polynomial 109, [16, 48, 26], ⟨158, true, (352669/1000000)⟩⟩, ⟨.polynomial 26, [41, 51], ⟨357, true, (2469/12500)⟩⟩, ⟨.polynomial 27, [7], ⟨123, true, (425133/1000000)⟩⟩, ⟨.polynomial 28, [3], ⟨134, false, (41517/62500)⟩⟩]
def state82 : List Endpoint := [⟨134, false, (41517/62500)⟩, ⟨123, true, (425133/1000000)⟩, ⟨357, true, (2469/12500)⟩, ⟨158, true, (352669/1000000)⟩, ⟨145, true, (20983/62500)⟩, ⟨139, true, (216981/500000)⟩, ⟨135, true, (124941/250000)⟩, ⟨134, true, (514011/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 28, [7], ⟨145, false, (485989/1000000)⟩⟩, ⟨.polynomial 85, [7], ⟨345, false, (125059/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [18, 86, 88, 25, 39, 36, 78], ⟨478, true, (55501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 5, 89, 17, 88, 8, 75], ⟨179, true, (129177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [72, 83, 23, 45, 14, 35, 80], ⟨456, true, (81271/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 75, 27, 53, 15, 0, 80], ⟨457, true, (73667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [70, 85, 89, 45, 48, 18, 43], ⟨46, true, (48543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [71, 86, 90, 46, 35, 14, 40], ⟨146, true, (146983/500000)⟩⟩]
def state83 : List Endpoint := [⟨146, true, (146983/500000)⟩, ⟨46, true, (48543/200000)⟩, ⟨457, true, (73667/500000)⟩, ⟨456, true, (81271/500000)⟩, ⟨179, true, (129177/1000000)⟩, ⟨478, true, (55501/500000)⟩, ⟨345, false, (125059/250000)⟩, ⟨145, false, (485989/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [72, 87, 91, 47, 44, 52, 5], ⟨467, true, (108439/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [73, 88, 92, 48, 44, 52, 41], ⟨469, true, (255983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [74, 89, 93, 49, 18, 16, 13], ⟨156, true, (387423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [75, 90, 94, 50, 38, 37, 41], ⟨167, true, (144079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 4, 50, 94, 74, 73], ⟨169, false, (569603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [60, 4, 93, 95, 25, 27], ⟨36, true, (76221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [61, 5, 94, 96, 23, 60], ⟨236, true, (77359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 6, 95, 97, 15, 89], ⟨146, false, (407689/1000000)⟩⟩]
def state84 : List Endpoint := [⟨146, false, (407689/1000000)⟩, ⟨236, true, (77359/500000)⟩, ⟨36, true, (76221/500000)⟩, ⟨169, false, (569603/1000000)⟩, ⟨167, true, (144079/1000000)⟩, ⟨156, true, (387423/1000000)⟩, ⟨469, true, (255983/1000000)⟩, ⟨467, true, (108439/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨146, false, (407689/1000000)⟩, ⟨236, true, (77359/500000)⟩, ⟨36, true, (76221/500000)⟩, ⟨169, false, (569603/1000000)⟩, ⟨167, true, (144079/1000000)⟩, ⟨156, true, (387423/1000000)⟩, ⟨469, true, (255983/1000000)⟩, ⟨467, true, (108439/500000)⟩, ⟨146, true, (146983/500000)⟩, ⟨46, true, (48543/200000)⟩, ⟨457, true, (73667/500000)⟩, ⟨456, true, (81271/500000)⟩, ⟨179, true, (129177/1000000)⟩, ⟨345, false, (125059/250000)⟩, ⟨145, false, (485989/1000000)⟩, ⟨134, false, (41517/62500)⟩, ⟨123, true, (425133/1000000)⟩, ⟨357, true, (2469/12500)⟩, ⟨145, true, (20983/62500)⟩, ⟨125, true, (18377/50000)⟩, ⟨234, true, (425133/1000000)⟩, ⟨35, true, (131141/200000)⟩, ⟨34, true, (236431/500000)⟩, ⟨25, true, (374663/1000000)⟩, ⟨13, true, (259567/1000000)⟩, ⟨689, true, (14879/62500)⟩, ⟨168, true, (198407/1000000)⟩, ⟨157, true, (96123/1000000)⟩, ⟨47, true, (178371/1000000)⟩, ⟨246, true, (44721/250000)⟩, ⟨479, true, (13337/100000)⟩, ⟨137, true, (106323/500000)⟩, ⟨124, true, (453377/1000000)⟩, ⟨59, true, (95189/1000000)⟩, ⟨148, true, (15133/100000)⟩, ⟨136, true, (69073/500000)⟩, ⟨239, true, (537799/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 24, 25, 27, 28, 29, 31, 33, 34, 36, 37, 40, 41, 42, 44, 45, 49, 54, 56, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 27, 52, 10, 22, 21, 24], ⟨37, true, (9439/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 28, 53, 11, 14, 16], ⟨347, false, (501497/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [16, 29, 54, 12, 41, 40], ⟨579, false, (201351/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [44, 15, 33, 55, 23, 19, 39], ⟨237, true, (443337/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 52, 16, 8, 22, 15, 57], ⟨457, true, (148401/1000000)⟩⟩, ⟨.polynomial 36, [7, 14, 64], ⟨34, true, (488157/1000000)⟩⟩, ⟨.polynomial 68, [5, 69, 23], ⟨35, true, (8351/12500)⟩⟩, ⟨.polynomial 38, [35, 70, 2], ⟨45, true, (104943/250000)⟩⟩]
def state85 : List Endpoint := [⟨45, true, (104943/250000)⟩, ⟨35, true, (8351/12500)⟩, ⟨34, true, (488157/1000000)⟩, ⟨457, true, (148401/1000000)⟩, ⟨237, true, (443337/1000000)⟩, ⟨579, false, (201351/1000000)⟩, ⟨347, false, (501497/1000000)⟩, ⟨37, true, (9439/25000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 69, [9, 37, 67], ⟨234, true, (213301/500000)⟩⟩, ⟨.polynomial 39, [68, 44, 17], ⟨134, true, (65639/125000)⟩⟩, ⟨.polynomial 40, [69, 67, 17], ⟨347, true, (201439/500000)⟩⟩, ⟨.polynomial 41, [70, 66, 17], ⟨349, true, (441983/1000000)⟩⟩, ⟨.polynomial 87, [29, 43, 39], ⟨135, true, (506289/1000000)⟩⟩, ⟨.polynomial 42, [44, 67, 25], ⟨139, true, (434823/1000000)⟩⟩, ⟨.polynomial 45, [66, 44, 26], ⟨149, true, (355547/1000000)⟩⟩, ⟨.polynomial 110, [8, 77, 39, 48, 61], ⟨15, true, (51731/500000)⟩⟩]
def state86 : List Endpoint := [⟨15, true, (51731/500000)⟩, ⟨149, true, (355547/1000000)⟩, ⟨139, true, (434823/1000000)⟩, ⟨135, true, (506289/1000000)⟩, ⟨349, true, (441983/1000000)⟩, ⟨347, true, (201439/500000)⟩, ⟨134, true, (65639/125000)⟩, ⟨234, true, (213301/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 72, [10, 73, 15, 75, 14], ⟨36, true, (80271/500000)⟩⟩, ⟨.polynomial 47, [8, 3, 33, 5, 32], ⟨239, true, (140529/250000)⟩⟩, ⟨.polynomial 78, [9, 75, 14, 77, 16], ⟨236, true, (6453/40000)⟩⟩, ⟨.polynomial 74, [51, 70, 48, 53, 19], ⟨248, true, (84911/500000)⟩⟩, ⟨.polynomial 111, [12, 70, 4, 73, 34], ⟨59, true, (100127/1000000)⟩⟩, ⟨.polynomial 80, [45, 6, 83, 11, 63], ⟨14, true, (204527/1000000)⟩⟩, ⟨.polynomial 98, [33, 48, 73, 27, 22], ⟨568, true, (4187/25000)⟩⟩, ⟨.polynomial 100, [14, 7, 13, 46, 39, 15, 70], ⟨124, true, (59803/125000)⟩⟩]
def state87 : List Endpoint := [⟨124, true, (59803/125000)⟩, ⟨568, true, (4187/25000)⟩, ⟨14, true, (204527/1000000)⟩, ⟨59, true, (100127/1000000)⟩, ⟨248, true, (84911/500000)⟩, ⟨236, true, (6453/40000)⟩, ⟨239, true, (140529/250000)⟩, ⟨36, true, (80271/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨124, true, (59803/125000)⟩, ⟨568, true, (4187/25000)⟩, ⟨14, true, (204527/1000000)⟩, ⟨59, true, (100127/1000000)⟩, ⟨248, true, (84911/500000)⟩, ⟨236, true, (6453/40000)⟩, ⟨239, true, (140529/250000)⟩, ⟨36, true, (80271/500000)⟩, ⟨15, true, (51731/500000)⟩, ⟨149, true, (355547/1000000)⟩, ⟨139, true, (434823/1000000)⟩, ⟨135, true, (506289/1000000)⟩, ⟨349, true, (441983/1000000)⟩, ⟨347, true, (201439/500000)⟩, ⟨134, true, (65639/125000)⟩, ⟨35, true, (8351/12500)⟩, ⟨457, true, (148401/1000000)⟩, ⟨237, true, (443337/1000000)⟩, ⟨579, false, (201351/1000000)⟩, ⟨146, false, (407689/1000000)⟩, ⟨456, true, (81271/500000)⟩, ⟨145, false, (485989/1000000)⟩, ⟨134, false, (41517/62500)⟩, ⟨123, true, (425133/1000000)⟩, ⟨357, true, (2469/12500)⟩, ⟨125, true, (18377/50000)⟩, ⟨25, true, (374663/1000000)⟩, ⟨13, true, (259567/1000000)⟩, ⟨689, true, (14879/62500)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 24, 35, 38, 39, 40, 41, 43, 47, 48, 49, 61, 62, 64, 67, 68, 69, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 8, [14, 49, 39, 15, 13, 8, 34], ⟨137, true, (221231/1000000)⟩⟩, ⟨.polynomial 55, [39, 18, 47, 14, 5, 44, 30], ⟨246, true, (183653/1000000)⟩⟩, ⟨.polynomial 10, [28, 41, 49, 4, 51, 2, 23], ⟨27, true, (202387/1000000)⟩⟩, ⟨.polynomial 81, [52, 12, 40, 5, 6, 42, 24], ⟨79, true, (126337/1000000)⟩⟩, ⟨.polynomial 101, [15, 2, 29, 49, 27, 24, 23], ⟨235, true, (481407/1000000)⟩⟩, ⟨.polynomial 102, [32, 42, 15, 54, 53, 29, 40], ⟨157, true, (49413/500000)⟩⟩, ⟨.polynomial 103, [1, 54, 32, 16, 37, 36, 42], ⟨129, true, (166209/1000000)⟩⟩, ⟨.polynomial 15, [58, 8, 22, 53, 33, 49, 40], ⟨68, true, (4671/31250)⟩⟩]
def state88 : List Endpoint := [⟨68, true, (4671/31250)⟩, ⟨129, true, (166209/1000000)⟩, ⟨157, true, (49413/500000)⟩, ⟨235, true, (481407/1000000)⟩, ⟨79, true, (126337/1000000)⟩, ⟨27, true, (202387/1000000)⟩, ⟨246, true, (183653/1000000)⟩, ⟨137, true, (221231/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 104, [31, 36, 18, 54, 1, 50, 40], ⟨168, true, (208641/1000000)⟩⟩, ⟨.polynomial 18, [18, 51, 19, 47, 21, 0, 31], ⟨689, true, (62369/250000)⟩⟩, ⟨.polynomial 59, [41, 60, 33], ⟨13, true, (269133/1000000)⟩⟩, ⟨.polynomial 82, [42, 8, 28], ⟨37, true, (99181/250000)⟩⟩, ⟨.polynomial 83, [0, 61, 36], ⟨35, true, (171811/250000)⟩⟩, ⟨.polynomial 83, [49, 1, 62], ⟨357, false, (386771/1000000)⟩⟩, ⟨.polynomial 112, [21, 6, 56], ⟨38, true, (201507/500000)⟩⟩, ⟨.polynomial 113, [3, 11, 55], ⟨39, true, (616061/1000000)⟩⟩]
def state89 : List Endpoint := [⟨39, true, (616061/1000000)⟩, ⟨38, true, (201507/500000)⟩, ⟨357, false, (386771/1000000)⟩, ⟨35, true, (171811/250000)⟩, ⟨37, true, (99181/250000)⟩, ⟨13, true, (269133/1000000)⟩, ⟨689, true, (62369/250000)⟩, ⟨168, true, (208641/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨39, true, (616061/1000000)⟩, ⟨38, true, (201507/500000)⟩, ⟨357, false, (386771/1000000)⟩, ⟨35, true, (171811/250000)⟩, ⟨13, true, (269133/1000000)⟩, ⟨689, true, (62369/250000)⟩, ⟨157, true, (49413/500000)⟩, ⟨246, true, (183653/1000000)⟩, ⟨137, true, (221231/1000000)⟩, ⟨248, true, (84911/500000)⟩, ⟨236, true, (6453/40000)⟩, ⟨239, true, (140529/250000)⟩, ⟨457, true, (148401/1000000)⟩, ⟨579, false, (201351/1000000)⟩, ⟨357, true, (2469/12500)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 5, 6, 10, 14, 15, 20, 21, 22, 32, 34, 40, 55, 56, 57, 58, 60, 61, 62] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 61, [10, 7, 20], ⟨234, true, (218989/500000)⟩⟩, ⟨.polynomial 62, [11, 22, 19], ⟨238, true, (13893/40000)⟩⟩, ⟨.polynomial 84, [16, 10, 8], ⟨135, true, (517577/1000000)⟩⟩, ⟨.polynomial 114, [5, 19, 16], ⟨359, false, (247561/500000)⟩⟩, ⟨.polynomial 25, [22, 21, 9], ⟨389, true, (108869/250000)⟩⟩, ⟨.polynomial 105, [17, 20, 11], ⟨145, true, (340227/1000000)⟩⟩, ⟨.polynomial 115, [1, 2], ⟨358, true, (224709/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨123, true, (218989/500000)⟩⟩]
def state90 : List Endpoint := [⟨123, true, (218989/500000)⟩, ⟨358, true, (224709/1000000)⟩, ⟨145, true, (340227/1000000)⟩, ⟨389, true, (108869/250000)⟩, ⟨359, false, (247561/500000)⟩, ⟨135, true, (517577/1000000)⟩, ⟨238, true, (13893/40000)⟩, ⟨234, true, (218989/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 28, [2], ⟨134, false, (659773/1000000)⟩⟩, ⟨.polynomial 85, [6], ⟨345, false, (482423/1000000)⟩⟩]
def state91 : List Endpoint := [⟨345, false, (482423/1000000)⟩, ⟨134, false, (659773/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-201507/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-171811/250000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-616061/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-269133/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-13893/40000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-218989/500000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-140529/250000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-218989/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-84911/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-224709/1000000),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-108869/250000),[])]
def factor12 : Polynomial := [((-517577/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor13 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((659773/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (201507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((201507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (171811/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((171811/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (616061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((616061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (269133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((269133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (13893/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((13893/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (218989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((218989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (140529/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((140529/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (218989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((218989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (84911/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((84911/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (224709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((224709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (108869/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((108869/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (482423/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((482423/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (659773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((659773/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(284719/500000)), ((31/251),(136531/500000)), ((363469/500000),(776029/1000000)), ((801843/1000000),(220/251)), ((226853/500000),(415883/500000)), ((581653/1000000),(220/251)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((976743/1000000),1), ((230631/500000),(535913/1000000)), ((31/251),(211939/500000)), ((746513/1000000),1)]

def box0 : Box := [((31/251),(284719/500000)), ((31/251),(136531/500000)), ((363469/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((215281/500000),(220/251)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((25207/40000),1), ((168983/1000000),(31657/55000)), ((31/251),(31657/55000)), ((74527/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(168983/1000000)⟩, ⟨1,2,true,(430589/1000000)⟩, ⟨2,2,true,(155441/250000)⟩, ⟨2,13,true,(74527/100000)⟩, ⟨3,0,false,(284719/500000)⟩, ⟨3,5,true,(215281/500000)⟩, ⟨4,1,false,(136531/500000)⟩, ⟨4,2,true,(363469/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(284719/500000)), ((31/251),(136531/500000)), ((363469/500000),(776029/1000000)), ((801843/1000000),(220/251)), ((23343/55000),(220/251)), ((581653/1000000),(220/251)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((778519/1000000),1), ((230631/500000),(31657/55000)), ((31/251),(31657/55000)), ((746513/1000000),1)]
def cutGroup1 : List Cut := [⟨4,11,true,(230631/500000)⟩, ⟨5,3,true,(581653/1000000)⟩, ⟨6,13,true,(746513/1000000)⟩, ⟨7,5,true,(581653/1000000)⟩, ⟨8,3,true,(655013/1000000)⟩, ⟨8,10,true,(778519/1000000)⟩, ⟨9,2,false,(776029/1000000)⟩, ⟨9,3,true,(801843/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨9,10,true,(976743/1000000)⟩, ⟨9,11,false,(535913/1000000)⟩, ⟨10,4,false,(415883/500000)⟩, ⟨11,12,false,(211939/500000)⟩, ⟨12,4,true,(226853/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor13.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor13 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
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
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_false p hbox hs hstate91


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmpmpp
