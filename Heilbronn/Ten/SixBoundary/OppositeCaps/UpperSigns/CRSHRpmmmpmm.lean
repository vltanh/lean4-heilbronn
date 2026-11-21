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

/-! The scalar contradiction of the CR/SH route Rpmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmpmm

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

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb10 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,0,4) false) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,2) true) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht18 (by rfl)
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
  have hf22 : SFact.Holds W (Bracket.fact (3,5,7) true) :=
    Plucker.infer_sound (p := ⟨3,0,5,7,9⟩) ht22
      (by decide : Plucker.infer ⟨3,0,5,7,9⟩ tb22 = some (Bracket.fact (3,5,7) true))
  let tb23 := (Bracket.fact (3,5,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (9,1,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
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
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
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
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨2,3,5,1,7⟩
def clause : Clause := [[(1,[235, 127]), (-1,[123, 257]), (-1,[237, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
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
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (1,[247, 137]), (-1,[127, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := earSupportTerms (2,3,4,7,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (-1,[257, 379]), (1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 2 5 7 8
def clause : Clause := [[(-1,[257, 389]), (1,[578, 239]), (-1,[278, 359]), (-1,[258, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 2 3 1 9
def clause : Clause := [[(-1,[123, 479]), (1,[139, 247]), (-1,[129, 347]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 9 2 4 5 8
def clause : Clause := [[(-1,[245, 689]), (-1,[458, 269]), (1,[258, 469]), (-1,[248, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(1,[237, 457]), (-1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 3 4 7 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,7,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 59, 40], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 1, [90, 63, 87, 67, 23], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [64, 55, 63, 56, 18], ⟨146, true, (11961/100000)⟩⟩, ⟨.polynomial 3, [69, 40, 65, 55, 8], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 4, [58, 43, 55, 45, 10], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [91, 41, 76, 67, 13], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [68, 38, 66, 43, 7], ⟨127, true, (54583/500000)⟩⟩, ⟨.polynomial 7, [60, 74, 52, 83, 57, 77, 27], ⟨469, true, (21037/200000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (21037/200000)⟩, ⟨127, true, (54583/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨146, true, (11961/100000)⟩, ⟨123, true, (11851/125000)⟩, ⟨247, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 67, 45, 73, 60, 68, 19], ⟨137, true, (49097/250000)⟩⟩, ⟨.polynomial 9, [61, 66, 52, 72, 59, 68, 24], ⟨479, true, (6461/62500)⟩⟩, ⟨.polynomial 10, [54, 67, 52, 69, 53, 68, 25], ⟨789, true, (6461/62500)⟩⟩, ⟨.polynomial 11, [73, 58, 48, 75, 4, 64, 10], ⟨136, true, (115619/1000000)⟩⟩, ⟨.polynomial 12, [53, 55, 43, 64, 50, 3, 12], ⟨357, true, (12189/100000)⟩⟩, ⟨.polynomial 13, [96, 50, 0, 7, 87, 67, 14], ⟨37, true, (161219/1000000)⟩⟩, ⟨.polynomial 14, [79, 51, 1, 76, 73, 68, 15], ⟨237, true, (203533/1000000)⟩⟩, ⟨.polynomial 15, [74, 51, 43, 77, 72, 52, 16], ⟨279, true, (128681/1000000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (128681/1000000)⟩, ⟨237, true, (203533/1000000)⟩, ⟨37, true, (161219/1000000)⟩, ⟨357, true, (12189/100000)⟩, ⟨136, true, (115619/1000000)⟩, ⟨789, true, (6461/62500)⟩, ⟨479, true, (6461/62500)⟩, ⟨137, true, (49097/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [39, 78, 0, 13, 72, 53, 16], ⟨267, true, (35099/250000)⟩⟩, ⟨.polynomial 17, [45, 71, 60, 58, 65, 54, 17], ⟨357, true, (128681/1000000)⟩⟩, ⟨.polynomial 18, [84, 43, 80, 62, 16, 52, 23], ⟨278, true, (4369/25000)⟩⟩, ⟨.polynomial 19, [5, 87, 62], ⟨39, true, (347219/1000000)⟩⟩, ⟨.polynomial 20, [97, 88, 10], ⟨49, true, (9043/31250)⟩⟩, ⟨.polynomial 21, [90, 89, 10], ⟨89, true, (9043/31250)⟩⟩, ⟨.polynomial 22, [7, 81, 4], ⟨235, true, (212607/500000)⟩⟩, ⟨.polynomial 22, [38, 8, 82], ⟨357, false, (57057/125000)⟩⟩]
def state2 : List Endpoint := [⟨357, false, (57057/125000)⟩, ⟨235, true, (212607/500000)⟩, ⟨89, true, (9043/31250)⟩, ⟨49, true, (9043/31250)⟩, ⟨39, true, (347219/1000000)⟩, ⟨278, true, (4369/25000)⟩, ⟨357, true, (128681/1000000)⟩, ⟨267, true, (35099/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [20, 83, 64], ⟨245, true, (350701/1000000)⟩⟩, ⟨.polynomial 24, [84, 8, 55], ⟨256, true, (81599/250000)⟩⟩, ⟨.polynomial 25, [85, 7, 55], ⟨258, true, (9019/25000)⟩⟩, ⟨.polynomial 26, [80, 72, 19], ⟨349, true, (58237/200000)⟩⟩, ⟨.polynomial 27, [19, 71, 52], ⟨139, true, (95597/250000)⟩⟩, ⟨.polynomial 28, [0, 41], ⟨129, true, (100927/1000000)⟩⟩, ⟨.polynomial 29, [74, 6], ⟨358, true, (9657/62500)⟩⟩, ⟨.polynomial 30, [97], ⟨123, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨358, true, (9657/62500)⟩, ⟨129, true, (100927/1000000)⟩, ⟨139, true, (95597/250000)⟩, ⟨349, true, (58237/200000)⟩, ⟨258, true, (9019/25000)⟩, ⟨256, true, (81599/250000)⟩, ⟨245, true, (350701/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [73], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,9, false⟩, [53, 79, 103, 114, 118, 45, 40], ⟨269, false, (174973/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [54, 80, 104, 115, 113, 89, 73], ⟨456, true, (63991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 81, 105, 116, 29, 89, 30], ⟨146, true, (81933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 82, 106, 117, 113, 88, 70], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [57, 83, 107, 118, 16, 9, 70], ⟨469, true, (156751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [54, 91, 99, 102, 31, 29, 75], ⟨167, true, (54923/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [54, 21, 98, 24, 124, 19, 112], ⟨79, true, (62199/500000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (62199/500000)⟩, ⟨167, true, (54923/500000)⟩, ⟨469, true, (156751/1000000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨146, true, (81933/500000)⟩, ⟨456, true, (63991/500000)⟩, ⟨269, false, (174973/250000)⟩, ⟨134, false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨79, true, (62199/500000)⟩, ⟨167, true, (54923/500000)⟩, ⟨469, true, (156751/1000000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨146, true, (81933/500000)⟩, ⟨456, true, (63991/500000)⟩, ⟨269, false, (174973/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (9657/62500)⟩, ⟨129, true, (100927/1000000)⟩, ⟨139, true, (95597/250000)⟩, ⟨258, true, (9019/25000)⟩, ⟨256, true, (81599/250000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨235, true, (212607/500000)⟩, ⟨89, true, (9043/31250)⟩, ⟨278, true, (4369/25000)⟩, ⟨357, true, (128681/1000000)⟩, ⟨267, true, (35099/250000)⟩, ⟨279, true, (128681/1000000)⟩, ⟨237, true, (203533/1000000)⟩, ⟨136, true, (115619/1000000)⟩, ⟨479, true, (6461/62500)⟩, ⟨137, true, (49097/250000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 28, 30, 31, 34, 35, 36, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 66, 67, 68, 71, 73, 75, 77, 78, 79, 83, 84, 85, 86, 87, 89, 91, 93, 94, 95, 99, 100, 101, 102, 106, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [42, 18, 69, 21, 73, 38], ⟨247, false, (90481/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [43, 19, 70, 22, 41, 33], ⟨378, false, (120049/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [44, 20, 71, 23, 72, 66], ⟨157, true, (1907/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [45, 21, 72, 24, 13, 14, 56], ⟨179, true, (8131/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,1, false⟩, [43, 63, 24, 25, 12, 35], ⟨137, false, (90481/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [44, 64, 25, 26, 19, 73, 62], ⟨457, true, (130041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [45, 65, 26, 27, 18, 15, 57], ⟨578, true, (68291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [45, 1, 76, 34, 79, 77], ⟨127, true, (117169/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (117169/1000000)⟩, ⟨578, true, (68291/500000)⟩, ⟨457, true, (130041/1000000)⟩, ⟨137, false, (90481/200000)⟩, ⟨179, true, (8131/62500)⟩, ⟨157, true, (1907/20000)⟩, ⟨378, false, (120049/250000)⟩, ⟨247, false, (90481/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [46, 2, 77, 35, 51, 41], ⟨347, false, (550887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 32, 29, 36, 97, 34, 84], ⟨17, true, (3001/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [16, 59, 30, 29, 24, 15, 67], ⟨457, true, (66837/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [18, 15, 33, 77, 42, 39], ⟨169, false, (582651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [3, 15, 75, 78, 96, 37, 2], ⟨16, true, (48499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [4, 16, 76, 79, 21, 85, 5], ⟨126, true, (102593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 11, 70, 3, 100, 99, 98], ⟨37, true, (177361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 12, 71, 4, 96, 94, 2], ⟨67, true, (123981/1000000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (123981/1000000)⟩, ⟨37, true, (177361/1000000)⟩, ⟨126, true, (102593/500000)⟩, ⟨16, true, (48499/500000)⟩, ⟨169, false, (582651/1000000)⟩, ⟨457, true, (66837/500000)⟩, ⟨17, true, (3001/31250)⟩, ⟨347, false, (550887/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [45, 13, 72, 5, 89, 31, 24], ⟨237, true, (9457/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [46, 14, 73, 6, 88, 30, 3], ⟨267, true, (31353/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [46, 14, 41, 74, 98, 94, 34], ⟨78, true, (124729/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 68, 15, 20, 45, 74, 73], ⟨478, true, (12037/125000)⟩⟩, ⟨.polynomial 32, [5, 20, 79], ⟨39, true, (394759/1000000)⟩⟩, ⟨.polynomial 33, [99, 2, 14], ⟨58, true, (354311/1000000)⟩⟩, ⟨.polynomial 34, [6, 22, 71], ⟨69, true, (341379/1000000)⟩⟩, ⟨.polynomial 35, [6, 92, 41], ⟨235, true, (104861/200000)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (104861/200000)⟩, ⟨69, true, (341379/1000000)⟩, ⟨58, true, (354311/1000000)⟩, ⟨39, true, (394759/1000000)⟩, ⟨478, true, (12037/125000)⟩, ⟨78, true, (124729/1000000)⟩, ⟨267, true, (31353/200000)⟩, ⟨237, true, (9457/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [66, 7, 93], ⟨357, false, (71473/200000)⟩⟩, ⟨.polynomial 36, [8, 45, 84], ⟨239, true, (104861/200000)⟩⟩, ⟨.polynomial 0, [53, 95, 15], ⟨245, true, (3131/8000)⟩⟩, ⟨.polynomial 37, [96, 44, 20], ⟨258, true, (202171/500000)⟩⟩, ⟨.polynomial 38, [10, 48, 77], ⟨269, true, (189223/500000)⟩⟩, ⟨.polynomial 39, [95, 92, 32], ⟨347, true, (309053/1000000)⟩⟩, ⟨.polynomial 40, [96, 91, 32], ⟨349, true, (342751/1000000)⟩⟩, ⟨.polynomial 41, [55, 90, 27], ⟨139, true, (104871/250000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (104871/250000)⟩, ⟨349, true, (342751/1000000)⟩, ⟨347, true, (309053/1000000)⟩, ⟨269, true, (189223/500000)⟩, ⟨258, true, (202171/500000)⟩, ⟨245, true, (3131/8000)⟩, ⟨239, true, (104861/200000)⟩, ⟨357, false, (71473/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨139, true, (104871/250000)⟩, ⟨349, true, (342751/1000000)⟩, ⟨347, true, (309053/1000000)⟩, ⟨269, true, (189223/500000)⟩, ⟨258, true, (202171/500000)⟩, ⟨245, true, (3131/8000)⟩, ⟨239, true, (104861/200000)⟩, ⟨357, false, (71473/200000)⟩, ⟨235, true, (104861/200000)⟩, ⟨69, true, (341379/1000000)⟩, ⟨58, true, (354311/1000000)⟩, ⟨39, true, (394759/1000000)⟩, ⟨478, true, (12037/125000)⟩, ⟨237, true, (9457/31250)⟩, ⟨37, true, (177361/1000000)⟩, ⟨457, true, (66837/500000)⟩, ⟨17, true, (3001/31250)⟩, ⟨347, false, (550887/1000000)⟩, ⟨578, true, (68291/500000)⟩, ⟨137, false, (90481/200000)⟩, ⟨179, true, (8131/62500)⟩, ⟨157, true, (1907/20000)⟩, ⟨378, false, (120049/250000)⟩, ⟨247, false, (90481/200000)⟩, ⟨79, true, (62199/500000)⟩, ⟨146, true, (81933/500000)⟩, ⟨269, false, (174973/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (9657/62500)⟩, ⟨479, true, (6461/62500)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 36, 38, 39, 40, 41, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 114, 115, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [15, 59, 21], ⟨145, true, (40253/125000)⟩⟩, ⟨.polynomial 43, [60, 31, 21], ⟨149, true, (40809/125000)⟩⟩, ⟨.polynomial 44, [30, 72, 15, 73, 47], ⟨127, true, (67711/500000)⟩⟩, ⟨.polynomial 45, [77, 69, 16, 71, 20], ⟨236, true, (24547/250000)⟩⟩, ⟨.polynomial 3, [78, 63, 77, 6, 31], ⟨247, true, (27239/125000)⟩⟩, ⟨.polynomial 4, [74, 66, 72, 4, 41], ⟨148, true, (60303/500000)⟩⟩, ⟨.polynomial 46, [14, 67, 11, 35, 45], ⟨345, true, (65071/500000)⟩⟩, ⟨.polynomial 47, [12, 63, 78, 67, 39], ⟨259, true, (103827/1000000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (103827/1000000)⟩, ⟨345, true, (65071/500000)⟩, ⟨148, true, (60303/500000)⟩, ⟨247, true, (27239/125000)⟩, ⟨236, true, (24547/250000)⟩, ⟨127, true, (67711/500000)⟩, ⟨149, true, (40809/125000)⟩, ⟨145, true, (40253/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [91, 8, 84, 36, 46], ⟨13, true, (112857/1000000)⟩⟩, ⟨.polynomial 5, [92, 7, 85, 82, 47], ⟨14, true, (4853/40000)⟩⟩, ⟨.polynomial 49, [24, 69, 26, 12, 29], ⟨47, true, (51031/500000)⟩⟩, ⟨.polynomial 50, [90, 72, 21, 78, 46], ⟨48, true, (102327/1000000)⟩⟩, ⟨.polynomial 51, [94, 12, 88, 18, 61], ⟨129, true, (52287/500000)⟩⟩, ⟨.polynomial 52, [14, 69, 13, 73, 44], ⟨359, true, (61579/500000)⟩⟩, ⟨.polynomial 53, [95, 84, 16, 98, 3, 22, 55], ⟨37, true, (93561/500000)⟩⟩, ⟨.polynomial 8, [84, 85, 74, 23, 17, 86, 56], ⟨137, true, (30049/125000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (30049/125000)⟩, ⟨37, true, (93561/500000)⟩, ⟨359, true, (61579/500000)⟩, ⟨129, true, (52287/500000)⟩, ⟨48, true, (102327/1000000)⟩, ⟨47, true, (51031/500000)⟩, ⟨14, true, (4853/40000)⟩, ⟨13, true, (112857/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [18, 8, 78, 21, 17, 86, 61], ⟨479, true, (33321/250000)⟩⟩, ⟨.polynomial 54, [76, 21, 29, 88, 11, 87, 58], ⟨178, true, (105813/1000000)⟩⟩, ⟨.polynomial 11, [91, 84, 77, 14, 15, 86, 41], ⟨136, true, (135269/1000000)⟩⟩, ⟨.polynomial 55, [77, 4, 94, 21, 7, 85, 41], ⟨46, true, (14489/125000)⟩⟩, ⟨.polynomial 12, [19, 82, 76, 22, 80, 4, 51], ⟨357, true, (17601/125000)⟩⟩, ⟨.polynomial 56, [11, 83, 80, 32, 37, 22, 55], ⟨47, true, (58631/500000)⟩⟩, ⟨.polynomial 15, [92, 20, 77, 95, 14, 81, 54], ⟨279, true, (138101/1000000)⟩⟩, ⟨.polynomial 16, [75, 96, 0, 48, 26, 82, 54], ⟨267, true, (2113/12500)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (2113/12500)⟩, ⟨279, true, (138101/1000000)⟩, ⟨47, true, (58631/500000)⟩, ⟨357, true, (17601/125000)⟩, ⟨46, true, (14489/125000)⟩, ⟨136, true, (135269/1000000)⟩, ⟨178, true, (105813/1000000)⟩, ⟨479, true, (33321/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [52, 79, 24, 94, 11, 3, 66], ⟨157, true, (105823/1000000)⟩⟩, ⟨.polynomial 58, [23, 90, 25, 83, 26, 78, 52], ⟨689, true, (140429/1000000)⟩⟩, ⟨.polynomial 18, [100, 8, 99, 89, 54, 38, 53], ⟨278, true, (121221/500000)⟩⟩, ⟨.polynomial 59, [107, 7, 95], ⟨34, true, (37739/125000)⟩⟩, ⟨.polynomial 19, [13, 52, 90], ⟨39, true, (10113/25000)⟩⟩, ⟨.polynomial 60, [7, 107, 44], ⟨45, true, (5374/15625)⟩⟩, ⟨.polynomial 20, [8, 54, 13], ⟨49, true, (11717/31250)⟩⟩, ⟨.polynomial 61, [27, 103, 99], ⟨234, true, (71047/250000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (71047/250000)⟩, ⟨49, true, (11717/31250)⟩, ⟨45, true, (5374/15625)⟩, ⟨39, true, (10113/25000)⟩, ⟨34, true, (37739/125000)⟩, ⟨278, true, (121221/500000)⟩, ⟨689, true, (140429/1000000)⟩, ⟨157, true, (105823/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨234, true, (71047/250000)⟩, ⟨49, true, (11717/31250)⟩, ⟨45, true, (5374/15625)⟩, ⟨39, true, (10113/25000)⟩, ⟨34, true, (37739/125000)⟩, ⟨278, true, (121221/500000)⟩, ⟨689, true, (140429/1000000)⟩, ⟨157, true, (105823/1000000)⟩, ⟨267, true, (2113/12500)⟩, ⟨279, true, (138101/1000000)⟩, ⟨47, true, (58631/500000)⟩, ⟨357, true, (17601/125000)⟩, ⟨46, true, (14489/125000)⟩, ⟨136, true, (135269/1000000)⟩, ⟨178, true, (105813/1000000)⟩, ⟨479, true, (33321/250000)⟩, ⟨137, true, (30049/125000)⟩, ⟨359, true, (61579/500000)⟩, ⟨14, true, (4853/40000)⟩, ⟨13, true, (112857/1000000)⟩, ⟨345, true, (65071/500000)⟩, ⟨148, true, (60303/500000)⟩, ⟨247, true, (27239/125000)⟩, ⟨349, true, (342751/1000000)⟩, ⟨347, true, (309053/1000000)⟩, ⟨357, false, (71473/200000)⟩, ⟨69, true, (341379/1000000)⟩, ⟨478, true, (12037/125000)⟩, ⟨237, true, (9457/31250)⟩, ⟨457, true, (66837/500000)⟩, ⟨17, true, (3001/31250)⟩, ⟨578, true, (68291/500000)⟩, ⟨179, true, (8131/62500)⟩, ⟨269, false, (174973/250000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 23, 25, 26, 27, 33, 34, 39, 41, 44, 45, 47, 48, 50, 52, 58, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [28, 72, 11], ⟨235, true, (33527/62500)⟩⟩, ⟨.polynomial 23, [23, 73, 30], ⟨245, true, (222293/500000)⟩⟩, ⟨.polynomial 25, [74, 7, 33], ⟨258, true, (59003/125000)⟩⟩, ⟨.polynomial 62, [11, 12, 57], ⟨269, true, (400141/1000000)⟩⟩, ⟨.polynomial 63, [15, 20, 11], ⟨135, true, (487023/1000000)⟩⟩, ⟨.polynomial 27, [21, 69, 37], ⟨139, true, (7242/15625)⟩⟩, ⟨.polynomial 64, [73, 72, 12], ⟨389, true, (326429/1000000)⟩⟩, ⟨.polynomial 65, [36, 68, 14], ⟨145, true, (332497/1000000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (332497/1000000)⟩, ⟨389, true, (326429/1000000)⟩, ⟨139, true, (7242/15625)⟩, ⟨135, true, (487023/1000000)⟩, ⟨269, true, (400141/1000000)⟩, ⟨258, true, (59003/125000)⟩, ⟨245, true, (222293/500000)⟩, ⟨235, true, (33527/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [2, 52], ⟨129, true, (122333/1000000)⟩⟩, ⟨.polynomial 29, [74, 34], ⟨358, true, (5673/31250)⟩⟩, ⟨.polynomial 30, [10], ⟨123, true, (71047/250000)⟩⟩, ⟨.polynomial 31, [3], ⟨134, false, (667503/1000000)⟩⟩, ⟨.polynomial 66, [7], ⟨345, false, (512977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [65, 80, 89, 94, 15, 33, 76], ⟨456, true, (69773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 81, 90, 95, 32, 85, 35], ⟨146, true, (16981/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 82, 91, 96, 25, 39, 42], ⟨467, true, (134059/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (134059/1000000)⟩, ⟨146, true, (16981/100000)⟩, ⟨456, true, (69773/500000)⟩, ⟨345, false, (512977/1000000)⟩, ⟨134, false, (667503/1000000)⟩, ⟨123, true, (71047/250000)⟩, ⟨358, true, (5673/31250)⟩, ⟨129, true, (122333/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [68, 83, 92, 97, 17, 39, 75], ⟨469, true, (44727/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 84, 93, 98, 47, 33, 31], ⟨167, true, (120937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [65, 29, 90, 46, 100, 21, 96], ⟨79, true, (5259/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [66, 30, 91, 47, 19, 62], ⟨247, false, (440651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [67, 31, 92, 48, 68, 7], ⟨347, false, (16231/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [68, 32, 93, 49, 66, 59], ⟨378, false, (477907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [69, 33, 94, 50, 95, 17], ⟨157, true, (13391/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [70, 34, 95, 51, 14, 17, 81], ⟨179, true, (144243/1000000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (144243/1000000)⟩, ⟨157, true, (13391/125000)⟩, ⟨378, false, (477907/1000000)⟩, ⟨347, false, (16231/31250)⟩, ⟨247, false, (440651/1000000)⟩, ⟨79, true, (5259/40000)⟩, ⟨167, true, (120937/1000000)⟩, ⟨469, true, (44727/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [68, 88, 33, 52, 22, 44, 86], ⟨457, true, (28647/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [69, 89, 34, 53, 22, 15, 81], ⟨578, true, (3121/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [69, 1, 98, 48, 101, 99], ⟨127, true, (68271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [69, 42, 36, 49, 110, 45, 104], ⟨17, true, (48731/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [61, 82, 37, 36, 26, 14, 90], ⟨457, true, (74451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [17, 14, 42, 99, 76, 72, 102], ⟨256, false, (600313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [18, 15, 43, 100, 67, 64], ⟨169, false, (570679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 15, 99, 101, 50, 49, 3], ⟨16, true, (26427/250000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (26427/250000)⟩, ⟨169, false, (570679/1000000)⟩, ⟨256, false, (600313/1000000)⟩, ⟨457, true, (74451/500000)⟩, ⟨17, true, (48731/500000)⟩, ⟨127, true, (68271/500000)⟩, ⟨578, true, (3121/20000)⟩, ⟨457, true, (28647/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [11, 16, 100, 102, 32, 60], ⟨236, true, (105071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [12, 17, 101, 103, 22, 108, 6], ⟨126, true, (56549/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [13, 18, 102, 104, 51, 96, 91], ⟨569, true, (6299/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [70, 12, 96, 6, 120, 119, 118], ⟨27, true, (7283/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [71, 13, 97, 7, 36, 35, 25], ⟨237, true, (20309/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [72, 14, 98, 8, 24, 25], ⟨347, false, (518299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [72, 14, 53, 99, 42, 57, 41], ⟨37, true, (648/3125)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [73, 15, 54, 100, 51, 7, 65], ⟨67, true, (146343/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (146343/1000000)⟩, ⟨37, true, (648/3125)⟩, ⟨347, false, (518299/1000000)⟩, ⟨237, true, (20309/62500)⟩, ⟨27, true, (7283/62500)⟩, ⟨569, true, (6299/62500)⟩, ⟨126, true, (56549/250000)⟩, ⟨236, true, (105071/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (146343/1000000)⟩, ⟨37, true, (648/3125)⟩, ⟨347, false, (518299/1000000)⟩, ⟨237, true, (20309/62500)⟩, ⟨27, true, (7283/62500)⟩, ⟨569, true, (6299/62500)⟩, ⟨126, true, (56549/250000)⟩, ⟨236, true, (105071/1000000)⟩, ⟨169, false, (570679/1000000)⟩, ⟨256, false, (600313/1000000)⟩, ⟨457, true, (74451/500000)⟩, ⟨17, true, (48731/500000)⟩, ⟨578, true, (3121/20000)⟩, ⟨179, true, (144243/1000000)⟩, ⟨157, true, (13391/125000)⟩, ⟨378, false, (477907/1000000)⟩, ⟨247, false, (440651/1000000)⟩, ⟨79, true, (5259/40000)⟩, ⟨167, true, (120937/1000000)⟩, ⟨469, true, (44727/250000)⟩, ⟨467, true, (134059/1000000)⟩, ⟨146, true, (16981/100000)⟩, ⟨345, false, (512977/1000000)⟩, ⟨134, false, (667503/1000000)⟩, ⟨123, true, (71047/250000)⟩, ⟨129, true, (122333/1000000)⟩, ⟨389, true, (326429/1000000)⟩, ⟨269, true, (400141/1000000)⟩, ⟨34, true, (37739/125000)⟩, ⟨278, true, (121221/500000)⟩, ⟨689, true, (140429/1000000)⟩, ⟨279, true, (138101/1000000)⟩, ⟨47, true, (58631/500000)⟩, ⟨357, true, (17601/125000)⟩, ⟨479, true, (33321/250000)⟩, ⟨137, true, (30049/125000)⟩, ⟨148, true, (60303/500000)⟩, ⟨247, true, (27239/125000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 33, 36, 44, 45, 46, 49, 50, 51, 55, 56, 61, 62, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [38, 13, 34, 63, 75, 6, 27], ⟨267, true, (173469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 14, 35, 64, 63, 58, 31], ⟨678, true, (100663/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [10, 58, 15, 20, 38, 64, 63], ⟨478, true, (48749/500000)⟩⟩, ⟨.polynomial 32, [4, 20, 69], ⟨39, true, (86367/200000)⟩⟩, ⟨.polynomial 67, [36, 84, 14], ⟨45, true, (89791/250000)⟩⟩, ⟨.polynomial 34, [5, 22, 61], ⟨69, true, (185409/500000)⟩⟩, ⟨.polynomial 68, [13, 81, 77], ⟨234, true, (291071/1000000)⟩⟩, ⟨.polynomial 35, [10, 80, 40], ⟨235, true, (17461/31250)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (17461/31250)⟩, ⟨234, true, (291071/1000000)⟩, ⟨69, true, (185409/500000)⟩, ⟨45, true, (89791/250000)⟩, ⟨39, true, (86367/200000)⟩, ⟨478, true, (48749/500000)⟩, ⟨678, true, (100663/1000000)⟩, ⟨267, true, (173469/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [57, 11, 81], ⟨357, false, (67009/200000)⟩⟩, ⟨.polynomial 36, [12, 40, 75], ⟨239, true, (111209/200000)⟩⟩, ⟨.polynomial 0, [47, 83, 20], ⟨245, true, (229907/500000)⟩⟩, ⟨.polynomial 37, [84, 40, 23], ⟨258, true, (122873/250000)⟩⟩, ⟨.polynomial 38, [11, 43, 68], ⟨269, true, (40457/100000)⟩⟩, ⟨.polynomial 39, [84, 82, 33], ⟨347, true, (320059/1000000)⟩⟩, ⟨.polynomial 40, [85, 81, 33], ⟨349, true, (91227/250000)⟩⟩, ⟨.polynomial 41, [50, 81, 28], ⟨139, true, (95527/200000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (95527/200000)⟩, ⟨349, true, (91227/250000)⟩, ⟨347, true, (320059/1000000)⟩, ⟨269, true, (40457/100000)⟩, ⟨258, true, (122873/250000)⟩, ⟨245, true, (229907/500000)⟩, ⟨239, true, (111209/200000)⟩, ⟨357, false, (67009/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 69, [85, 84, 14], ⟨378, true, (286663/1000000)⟩⟩, ⟨.polynomial 42, [27, 80, 31], ⟨145, true, (34903/100000)⟩⟩, ⟨.polynomial 43, [81, 52, 31], ⟨149, true, (370527/1000000)⟩⟩, ⟨.polynomial 70, [104, 44, 101, 9, 67], ⟨29, true, (95591/1000000)⟩⟩, ⟨.polynomial 44, [44, 93, 23, 94, 69], ⟨127, true, (14351/100000)⟩⟩, ⟨.polynomial 71, [102, 88, 17, 89, 61], ⟨36, true, (1497/15625)⟩⟩, ⟨.polynomial 45, [15, 91, 25, 93, 24], ⟨236, true, (110533/1000000)⟩⟩, ⟨.polynomial 72, [51, 88, 18, 93, 45], ⟨48, true, (119849/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (119849/1000000)⟩, ⟨236, true, (110533/1000000)⟩, ⟨36, true, (1497/15625)⟩, ⟨127, true, (14351/100000)⟩, ⟨29, true, (95591/1000000)⟩, ⟨149, true, (370527/1000000)⟩, ⟨145, true, (34903/100000)⟩, ⟨378, true, (286663/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 73, [17, 89, 13, 94, 46], ⟨248, true, (136131/1000000)⟩⟩, ⟨.polynomial 3, [18, 88, 101, 11, 48], ⟨247, true, (30507/125000)⟩⟩, ⟨.polynomial 4, [98, 91, 96, 8, 48], ⟨148, true, (70111/500000)⟩⟩, ⟨.polynomial 47, [16, 87, 101, 91, 66], ⟨259, true, (22977/200000)⟩⟩, ⟨.polynomial 48, [110, 12, 106, 52, 71], ⟨13, true, (30773/250000)⟩⟩, ⟨.polynomial 5, [111, 10, 107, 105, 72], ⟨14, true, (128443/1000000)⟩⟩, ⟨.polynomial 52, [15, 90, 14, 94, 68], ⟨359, true, (68067/500000)⟩⟩, ⟨.polynomial 53, [59, 104, 17, 114, 63, 23, 77], ⟨37, true, (210177/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (210177/1000000)⟩, ⟨359, true, (68067/500000)⟩, ⟨14, true, (128443/1000000)⟩, ⟨13, true, (30773/250000)⟩, ⟨259, true, (22977/200000)⟩, ⟨148, true, (70111/500000)⟩, ⟨247, true, (30507/125000)⟩, ⟨248, true, (136131/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 8, [104, 105, 95, 24, 18, 106, 78], ⟨137, true, (124521/500000)⟩⟩, ⟨.polynomial 9, [19, 5, 99, 22, 18, 106, 82], ⟨479, true, (150691/1000000)⟩⟩, ⟨.polynomial 10, [17, 6, 60, 107, 100, 22, 83], ⟨789, true, (36189/250000)⟩⟩, ⟨.polynomial 54, [98, 23, 32, 109, 8, 108, 81], ⟨178, true, (120641/1000000)⟩⟩, ⟨.polynomial 11, [112, 105, 99, 13, 15, 107, 52], ⟨136, true, (14319/100000)⟩⟩, ⟨.polynomial 55, [99, 5, 114, 23, 13, 106, 52], ⟨46, true, (25301/200000)⟩⟩, ⟨.polynomial 12, [20, 104, 98, 24, 102, 5, 76], ⟨357, true, (148347/1000000)⟩⟩, ⟨.polynomial 74, [122, 105, 112, 35, 43, 8, 86], ⟨57, true, (47123/500000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (47123/500000)⟩, ⟨357, true, (148347/1000000)⟩, ⟨46, true, (25301/200000)⟩, ⟨136, true, (14319/100000)⟩, ⟨178, true, (120641/1000000)⟩, ⟨789, true, (36189/250000)⟩, ⟨479, true, (150691/1000000)⟩, ⟨137, true, (124521/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨57, true, (47123/500000)⟩, ⟨357, true, (148347/1000000)⟩, ⟨46, true, (25301/200000)⟩, ⟨136, true, (14319/100000)⟩, ⟨178, true, (120641/1000000)⟩, ⟨789, true, (36189/250000)⟩, ⟨479, true, (150691/1000000)⟩, ⟨137, true, (124521/500000)⟩, ⟨37, true, (210177/1000000)⟩, ⟨359, true, (68067/500000)⟩, ⟨14, true, (128443/1000000)⟩, ⟨13, true, (30773/250000)⟩, ⟨259, true, (22977/200000)⟩, ⟨148, true, (70111/500000)⟩, ⟨247, true, (30507/125000)⟩, ⟨248, true, (136131/1000000)⟩, ⟨48, true, (119849/1000000)⟩, ⟨236, true, (110533/1000000)⟩, ⟨36, true, (1497/15625)⟩, ⟨29, true, (95591/1000000)⟩, ⟨149, true, (370527/1000000)⟩, ⟨145, true, (34903/100000)⟩, ⟨378, true, (286663/1000000)⟩, ⟨139, true, (95527/200000)⟩, ⟨349, true, (91227/250000)⟩, ⟨347, true, (320059/1000000)⟩, ⟨269, true, (40457/100000)⟩, ⟨357, false, (67009/200000)⟩, ⟨234, true, (291071/1000000)⟩, ⟨69, true, (185409/500000)⟩, ⟨39, true, (86367/200000)⟩, ⟨478, true, (48749/500000)⟩, ⟨237, true, (20309/62500)⟩, ⟨27, true, (7283/62500)⟩, ⟨569, true, (6299/62500)⟩, ⟨256, false, (600313/1000000)⟩, ⟨457, true, (74451/500000)⟩, ⟨17, true, (48731/500000)⟩, ⟨578, true, (3121/20000)⟩, ⟨179, true, (144243/1000000)⟩, ⟨79, true, (5259/40000)⟩, ⟨146, true, (16981/100000)⟩, ⟨345, false, (512977/1000000)⟩, ⟨134, false, (667503/1000000)⟩, ⟨123, true, (71047/250000)⟩, ⟨129, true, (122333/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 31, 33, 34, 36, 37, 43, 44, 45, 49, 50, 51, 52, 53, 57, 61, 62, 63, 64, 65, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [80, 20, 66, 83, 12, 70, 47], ⟨279, true, (73503/500000)⟩⟩, ⟨.polynomial 16, [64, 84, 0, 42, 27, 71, 47], ⟨267, true, (88657/500000)⟩⟩, ⟨.polynomial 75, [65, 23, 68, 43, 36, 72, 48], ⟨567, true, (25029/250000)⟩⟩, ⟨.polynomial 76, [14, 9, 88, 28, 33, 73, 51], ⟨47, true, (4007/31250)⟩⟩, ⟨.polynomial 57, [48, 70, 27, 84, 49, 5, 58], ⟨157, true, (7387/62500)⟩⟩, ⟨.polynomial 58, [25, 80, 28, 74, 29, 69, 48], ⟨689, true, (169011/1000000)⟩⟩, ⟨.polynomial 18, [34, 10, 89, 28, 50, 37, 49], ⟨278, true, (55277/200000)⟩⟩, ⟨.polynomial 59, [25, 9, 85], ⟨34, true, (315313/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (315313/1000000)⟩, ⟨278, true, (55277/200000)⟩, ⟨689, true, (169011/1000000)⟩, ⟨157, true, (7387/62500)⟩, ⟨47, true, (4007/31250)⟩, ⟨567, true, (25029/250000)⟩, ⟨267, true, (88657/500000)⟩, ⟨279, true, (73503/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 19, [16, 48, 81], ⟨39, true, (108663/250000)⟩⟩, ⟨.polynomial 20, [5, 49, 15], ⟨49, true, (41039/100000)⟩⟩, ⟨.polynomial 61, [27, 92, 88], ⟨234, true, (296533/1000000)⟩⟩, ⟨.polynomial 22, [43, 91, 12], ⟨235, true, (566291/1000000)⟩⟩, ⟨.polynomial 23, [26, 92, 48], ⟨245, true, (242979/500000)⟩⟩, ⟨.polynomial 77, [27, 12, 19], ⟨249, true, (541753/1000000)⟩⟩, ⟨.polynomial 25, [94, 7, 52], ⟨258, true, (105087/200000)⟩⟩, ⟨.polynomial 63, [16, 22, 10], ⟨135, true, (515581/1000000)⟩⟩]
def state24 : List Endpoint := [⟨135, true, (515581/1000000)⟩, ⟨258, true, (105087/200000)⟩, ⟨249, true, (541753/1000000)⟩, ⟨245, true, (242979/500000)⟩, ⟨235, true, (566291/1000000)⟩, ⟨234, true, (296533/1000000)⟩, ⟨49, true, (41039/100000)⟩, ⟨39, true, (108663/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [23, 89, 55], ⟨139, true, (97257/200000)⟩⟩, ⟨.polynomial 64, [92, 91, 11], ⟨389, true, (355011/1000000)⟩⟩, ⟨.polynomial 65, [54, 88, 13], ⟨145, true, (180047/500000)⟩⟩, ⟨.polynomial 28, [2, 73], ⟨129, true, (2567/20000)⟩⟩, ⟨.polynomial 29, [42, 47], ⟨358, true, (192777/1000000)⟩⟩, ⟨.polynomial 78, [46, 63], ⟨357, true, (159567/1000000)⟩⟩, ⟨.polynomial 30, [11], ⟨123, true, (296533/1000000)⟩⟩, ⟨.polynomial 31, [4], ⟨134, false, (319953/500000)⟩⟩]
def state25 : List Endpoint := [⟨134, false, (319953/500000)⟩, ⟨123, true, (296533/1000000)⟩, ⟨357, true, (159567/1000000)⟩, ⟨358, true, (192777/1000000)⟩, ⟨129, true, (2567/20000)⟩, ⟨145, true, (180047/500000)⟩, ⟨389, true, (355011/1000000)⟩, ⟨139, true, (97257/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [8], ⟨345, false, (484419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [87, 3, 25, 33, 41, 102, 97], ⟨478, true, (97887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [87, 101, 110, 44, 36, 105, 39], ⟨146, true, (89113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 102, 111, 45, 23, 52, 1], ⟨467, true, (69343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 103, 112, 46, 18, 52, 96], ⟨469, true, (23527/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [90, 104, 113, 47, 66, 36, 33], ⟨167, true, (125811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [86, 8, 110, 62, 19, 83], ⟨247, false, (421937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [87, 9, 111, 63, 88, 6], ⟨347, false, (50271/100000)⟩⟩]
def state26 : List Endpoint := [⟨347, false, (50271/100000)⟩, ⟨247, false, (421937/1000000)⟩, ⟨167, true, (125811/1000000)⟩, ⟨469, true, (23527/125000)⟩, ⟨467, true, (69343/500000)⟩, ⟨146, true, (89113/500000)⟩, ⟨478, true, (97887/1000000)⟩, ⟨345, false, (484419/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨347, false, (50271/100000)⟩, ⟨247, false, (421937/1000000)⟩, ⟨167, true, (125811/1000000)⟩, ⟨469, true, (23527/125000)⟩, ⟨467, true, (69343/500000)⟩, ⟨146, true, (89113/500000)⟩, ⟨345, false, (484419/1000000)⟩, ⟨134, false, (319953/500000)⟩, ⟨123, true, (296533/1000000)⟩, ⟨357, true, (159567/1000000)⟩, ⟨358, true, (192777/1000000)⟩, ⟨129, true, (2567/20000)⟩, ⟨389, true, (355011/1000000)⟩, ⟨139, true, (97257/200000)⟩, ⟨258, true, (105087/200000)⟩, ⟨249, true, (541753/1000000)⟩, ⟨245, true, (242979/500000)⟩, ⟨235, true, (566291/1000000)⟩, ⟨234, true, (296533/1000000)⟩, ⟨39, true, (108663/250000)⟩, ⟨34, true, (315313/1000000)⟩, ⟨278, true, (55277/200000)⟩, ⟨689, true, (169011/1000000)⟩, ⟨157, true, (7387/62500)⟩, ⟨47, true, (4007/31250)⟩, ⟨567, true, (25029/250000)⟩, ⟨267, true, (88657/500000)⟩, ⟨279, true, (73503/500000)⟩, ⟨46, true, (25301/200000)⟩, ⟨136, true, (14319/100000)⟩, ⟨789, true, (36189/250000)⟩, ⟨479, true, (150691/1000000)⟩, ⟨137, true, (124521/500000)⟩, ⟨37, true, (210177/1000000)⟩, ⟨359, true, (68067/500000)⟩, ⟨14, true, (128443/1000000)⟩, ⟨13, true, (30773/250000)⟩, ⟨247, true, (30507/125000)⟩, ⟨248, true, (136131/1000000)⟩, ⟨29, true, (95591/1000000)⟩, ⟨69, true, (185409/500000)⟩, ⟨237, true, (20309/62500)⟩, ⟨27, true, (7283/62500)⟩, ⟨256, false, (600313/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 61, 64, 65, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [54, 9, 75, 41, 38, 72, 67], ⟨478, true, (102139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [55, 10, 76, 42, 12, 14, 64], ⟨179, true, (18633/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,1, false⟩, [54, 70, 29, 43, 10, 48], ⟨137, false, (433447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [55, 71, 30, 44, 17, 13, 64], ⟨578, true, (2592/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 35, 31, 41, 86, 39, 84], ⟨17, true, (1546/15625)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [48, 30, 31, 80, 44, 86, 45], ⟨79, true, (136471/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 36, 33, 27, 22, 73, 72], ⟨457, true, (78949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [14, 12, 36, 80, 61, 58, 83], ⟨256, false, (592949/1000000)⟩⟩]
def state27 : List Endpoint := [⟨256, false, (592949/1000000)⟩, ⟨457, true, (78949/500000)⟩, ⟨79, true, (136471/1000000)⟩, ⟨17, true, (1546/15625)⟩, ⟨578, true, (2592/15625)⟩, ⟨137, false, (433447/1000000)⟩, ⟨179, true, (18633/125000)⟩, ⟨478, true, (102139/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [15, 13, 37, 81, 42, 74, 71], ⟨569, true, (105013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [9, 13, 80, 82, 94, 93, 51], ⟨26, true, (109871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [10, 14, 81, 83, 30, 43], ⟨36, true, (48607/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [11, 15, 82, 84, 47, 46, 6], ⟨16, true, (111063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [12, 16, 83, 85, 30, 53], ⟨236, true, (114971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 36, 78, 6, 97, 96, 95], ⟨27, true, (117829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 37, 79, 7, 32, 31, 22], ⟨237, true, (340119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 38, 80, 8, 21, 22], ⟨347, false, (483383/1000000)⟩⟩]
def state28 : List Endpoint := [⟨347, false, (483383/1000000)⟩, ⟨237, true, (340119/1000000)⟩, ⟨27, true, (117829/1000000)⟩, ⟨236, true, (114971/1000000)⟩, ⟨16, true, (111063/1000000)⟩, ⟨36, true, (48607/500000)⟩, ⟨26, true, (109871/1000000)⟩, ⟨569, true, (105013/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [60, 14, 47, 81, 36, 52, 35], ⟨37, true, (223213/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 15, 48, 82, 45, 5, 57], ⟨67, true, (19629/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 16, 49, 83, 82, 78, 40], ⟨678, true, (105281/1000000)⟩⟩, ⟨.polynomial 79, [8, 47, 92], ⟨34, true, (316719/1000000)⟩⟩, ⟨.polynomial 32, [3, 14, 88], ⟨39, true, (113171/250000)⟩⟩, ⟨.polynomial 34, [3, 15, 80], ⟨69, true, (386503/1000000)⟩⟩, ⟨.polynomial 68, [9, 99, 95], ⟨234, true, (300971/1000000)⟩⟩, ⟨.polynomial 35, [8, 98, 32], ⟨235, true, (296343/500000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (296343/500000)⟩, ⟨234, true, (300971/1000000)⟩, ⟨69, true, (386503/1000000)⟩, ⟨39, true, (113171/250000)⟩, ⟨34, true, (316719/1000000)⟩, ⟨678, true, (105281/1000000)⟩, ⟨67, true, (19629/125000)⟩, ⟨37, true, (223213/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [78, 9, 99], ⟨357, false, (31987/100000)⟩⟩, ⟨.polynomial 36, [10, 52, 93], ⟨239, true, (4641/8000)⟩⟩, ⟨.polynomial 0, [63, 101, 19], ⟨245, true, (247477/500000)⟩⟩, ⟨.polynomial 37, [102, 48, 23], ⟨258, true, (535273/1000000)⟩⟩, ⟨.polynomial 39, [101, 99, 32], ⟨347, true, (162343/500000)⟩⟩, ⟨.polynomial 40, [102, 98, 32], ⟨349, true, (46777/125000)⟩⟩, ⟨.polynomial 41, [62, 98, 28], ⟨139, true, (245553/500000)⟩⟩, ⟨.polynomial 69, [102, 101, 12], ⟨378, true, (291281/1000000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (291281/1000000)⟩, ⟨139, true, (245553/500000)⟩, ⟨349, true, (46777/125000)⟩, ⟨347, true, (162343/500000)⟩, ⟨258, true, (535273/1000000)⟩, ⟨245, true, (247477/500000)⟩, ⟨239, true, (4641/8000)⟩, ⟨357, false, (31987/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨378, true, (291281/1000000)⟩, ⟨139, true, (245553/500000)⟩, ⟨349, true, (46777/125000)⟩, ⟨347, true, (162343/500000)⟩, ⟨258, true, (535273/1000000)⟩, ⟨245, true, (247477/500000)⟩, ⟨239, true, (4641/8000)⟩, ⟨357, false, (31987/100000)⟩, ⟨235, true, (296343/500000)⟩, ⟨234, true, (300971/1000000)⟩, ⟨69, true, (386503/1000000)⟩, ⟨39, true, (113171/250000)⟩, ⟨34, true, (316719/1000000)⟩, ⟨37, true, (223213/1000000)⟩, ⟨347, false, (483383/1000000)⟩, ⟨237, true, (340119/1000000)⟩, ⟨27, true, (117829/1000000)⟩, ⟨26, true, (109871/1000000)⟩, ⟨569, true, (105013/1000000)⟩, ⟨256, false, (592949/1000000)⟩, ⟨457, true, (78949/500000)⟩, ⟨79, true, (136471/1000000)⟩, ⟨17, true, (1546/15625)⟩, ⟨578, true, (2592/15625)⟩, ⟨137, false, (433447/1000000)⟩, ⟨179, true, (18633/125000)⟩, ⟨478, true, (102139/1000000)⟩, ⟨247, false, (421937/1000000)⟩, ⟨167, true, (125811/1000000)⟩, ⟨467, true, (69343/500000)⟩, ⟨146, true, (89113/500000)⟩, ⟨345, false, (484419/1000000)⟩, ⟨134, false, (319953/500000)⟩, ⟨123, true, (296533/1000000)⟩, ⟨357, true, (159567/1000000)⟩, ⟨129, true, (2567/20000)⟩, ⟨389, true, (355011/1000000)⟩, ⟨249, true, (541753/1000000)⟩, ⟨157, true, (7387/62500)⟩, ⟨47, true, (4007/31250)⟩, ⟨479, true, (150691/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 47, 55, 56, 63, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [20, 61, 38], ⟨145, true, (36909/100000)⟩⟩, ⟨.polynomial 43, [62, 41, 26], ⟨149, true, (78551/200000)⟩⟩, ⟨.polynomial 70, [83, 37, 80, 8, 51], ⟨29, true, (12479/125000)⟩⟩, ⟨.polynomial 44, [36, 74, 18, 75, 53], ⟨127, true, (150097/1000000)⟩⟩, ⟨.polynomial 80, [16, 71, 17, 73, 18], ⟨36, true, (103879/1000000)⟩⟩, ⟨.polynomial 45, [14, 72, 20, 74, 19], ⟨236, true, (123341/1000000)⟩⟩, ⟨.polynomial 73, [15, 69, 11, 74, 37], ⟨248, true, (152803/1000000)⟩⟩, ⟨.polynomial 3, [16, 68, 81, 10, 39], ⟨247, true, (259089/1000000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (259089/1000000)⟩, ⟨248, true, (152803/1000000)⟩, ⟨236, true, (123341/1000000)⟩, ⟨36, true, (103879/1000000)⟩, ⟨127, true, (150097/1000000)⟩, ⟨29, true, (12479/125000)⟩, ⟨149, true, (78551/200000)⟩, ⟨145, true, (36909/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 81, [1, 70, 45, 71, 55], ⟨489, true, (46807/500000)⟩⟩, ⟨.polynomial 4, [79, 72, 77, 8, 40], ⟨148, true, (152339/1000000)⟩⟩, ⟨.polynomial 47, [15, 69, 82, 72, 52], ⟨259, true, (120563/1000000)⟩⟩, ⟨.polynomial 48, [89, 12, 87, 44, 56], ⟨13, true, (127263/1000000)⟩⟩, ⟨.polynomial 5, [90, 10, 88, 86, 57], ⟨14, true, (26407/200000)⟩⟩, ⟨.polynomial 82, [40, 37, 28, 74, 16], ⟨127, false, (232927/500000)⟩⟩, ⟨.polynomial 52, [16, 73, 15, 76, 55], ⟨359, true, (69907/500000)⟩⟩, ⟨.polynomial 83, [8, 25, 6, 32, 52, 90, 59], ⟨46, true, (136597/1000000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (136597/1000000)⟩, ⟨359, true, (69907/500000)⟩, ⟨127, false, (232927/500000)⟩, ⟨14, true, (26407/200000)⟩, ⟨13, true, (127263/1000000)⟩, ⟨259, true, (120563/1000000)⟩, ⟨148, true, (152339/1000000)⟩, ⟨489, true, (46807/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [28, 87, 19, 95, 55, 24, 63], ⟨37, true, (228433/1000000)⟩⟩, ⟨.polynomial 8, [87, 88, 78, 25, 20, 89, 64], ⟨137, true, (255301/1000000)⟩⟩, ⟨.polynomial 9, [21, 7, 82, 23, 20, 89, 68], ⟨479, true, (31867/200000)⟩⟩, ⟨.polynomial 10, [19, 8, 55, 90, 83, 23, 69], ⟨789, true, (78297/500000)⟩⟩, ⟨.polynomial 54, [81, 24, 46, 92, 10, 91, 67], ⟨178, true, (25973/200000)⟩⟩, ⟨.polynomial 11, [95, 88, 82, 15, 17, 90, 48], ⟨136, true, (30763/200000)⟩⟩, ⟨.polynomial 15, [93, 20, 80, 96, 11, 83, 64], ⟨279, true, (30303/200000)⟩⟩, ⟨.polynomial 75, [78, 22, 81, 53, 41, 84, 64], ⟨567, true, (527/5000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (527/5000)⟩, ⟨279, true, (30303/200000)⟩, ⟨136, true, (30763/200000)⟩, ⟨178, true, (25973/200000)⟩, ⟨789, true, (78297/500000)⟩, ⟨479, true, (31867/200000)⟩, ⟨137, true, (255301/1000000)⟩, ⟨37, true, (228433/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 76, [12, 5, 100, 27, 35, 85, 67], ⟨47, true, (134163/1000000)⟩⟩, ⟨.polynomial 57, [58, 83, 26, 96, 60, 59, 73], ⟨157, true, (62239/500000)⟩⟩, ⟨.polynomial 84, [35, 54, 100, 93, 59, 55, 58], ⟨267, true, (185123/1000000)⟩⟩, ⟨.polynomial 58, [25, 93, 28, 87, 29, 83, 59], ⟨689, true, (182841/1000000)⟩⟩, ⟨.polynomial 18, [37, 7, 102, 28, 61, 54, 60], ⟨278, true, (301603/1000000)⟩⟩, ⟨.polynomial 59, [24, 13, 98], ⟨34, true, (83369/250000)⟩⟩, ⟨.polynomial 19, [13, 51, 94], ⟨39, true, (28619/62500)⟩⟩, ⟨.polynomial 20, [6, 52, 12], ⟨49, true, (429969/1000000)⟩⟩]
def state34 : List Endpoint := [⟨49, true, (429969/1000000)⟩, ⟨39, true, (28619/62500)⟩, ⟨34, true, (83369/250000)⟩, ⟨278, true, (301603/1000000)⟩, ⟨689, true, (182841/1000000)⟩, ⟨267, true, (185123/1000000)⟩, ⟨157, true, (62239/500000)⟩, ⟨47, true, (134163/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [26, 105, 101], ⟨234, true, (309341/1000000)⟩⟩, ⟨.polynomial 23, [25, 104, 53], ⟨245, true, (509987/1000000)⟩⟩, ⟨.polynomial 77, [26, 11, 15], ⟨249, true, (569939/1000000)⟩⟩, ⟨.polynomial 25, [106, 6, 58], ⟨258, true, (560491/1000000)⟩⟩, ⟨.polynomial 85, [105, 14, 66], ⟨134, true, (425041/1000000)⟩⟩, ⟨.polynomial 63, [71, 19, 11], ⟨135, true, (269673/500000)⟩⟩, ⟨.polynomial 27, [20, 102, 63], ⟨139, true, (99473/200000)⟩⟩, ⟨.polynomial 64, [105, 104, 11], ⟨389, true, (368841/1000000)⟩⟩]
def state35 : List Endpoint := [⟨389, true, (368841/1000000)⟩, ⟨139, true, (99473/200000)⟩, ⟨135, true, (269673/500000)⟩, ⟨134, true, (425041/1000000)⟩, ⟨258, true, (560491/1000000)⟩, ⟨249, true, (569939/1000000)⟩, ⟨245, true, (509987/1000000)⟩, ⟨234, true, (309341/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨389, true, (368841/1000000)⟩, ⟨139, true, (99473/200000)⟩, ⟨135, true, (269673/500000)⟩, ⟨134, true, (425041/1000000)⟩, ⟨258, true, (560491/1000000)⟩, ⟨249, true, (569939/1000000)⟩, ⟨245, true, (509987/1000000)⟩, ⟨234, true, (309341/1000000)⟩, ⟨49, true, (429969/1000000)⟩, ⟨39, true, (28619/62500)⟩, ⟨34, true, (83369/250000)⟩, ⟨278, true, (301603/1000000)⟩, ⟨689, true, (182841/1000000)⟩, ⟨267, true, (185123/1000000)⟩, ⟨157, true, (62239/500000)⟩, ⟨47, true, (134163/1000000)⟩, ⟨567, true, (527/5000)⟩, ⟨279, true, (30303/200000)⟩, ⟨136, true, (30763/200000)⟩, ⟨178, true, (25973/200000)⟩, ⟨789, true, (78297/500000)⟩, ⟨479, true, (31867/200000)⟩, ⟨137, true, (255301/1000000)⟩, ⟨37, true, (228433/1000000)⟩, ⟨46, true, (136597/1000000)⟩, ⟨359, true, (69907/500000)⟩, ⟨127, false, (232927/500000)⟩, ⟨14, true, (26407/200000)⟩, ⟨13, true, (127263/1000000)⟩, ⟨148, true, (152339/1000000)⟩, ⟨489, true, (46807/500000)⟩, ⟨247, true, (259089/1000000)⟩, ⟨248, true, (152803/1000000)⟩, ⟨36, true, (103879/1000000)⟩, ⟨29, true, (12479/125000)⟩, ⟨378, true, (291281/1000000)⟩, ⟨349, true, (46777/125000)⟩, ⟨347, true, (162343/500000)⟩, ⟨357, false, (31987/100000)⟩, ⟨235, true, (296343/500000)⟩, ⟨69, true, (386503/1000000)⟩, ⟨347, false, (483383/1000000)⟩, ⟨237, true, (340119/1000000)⟩, ⟨27, true, (117829/1000000)⟩, ⟨256, false, (592949/1000000)⟩, ⟨457, true, (78949/500000)⟩, ⟨17, true, (1546/15625)⟩, ⟨478, true, (102139/1000000)⟩, ⟨345, false, (484419/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 37, 40, 42, 43, 47, 48, 50, 54, 55, 56, 59, 60, 62, 66, 71, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 65, [45, 67, 14], ⟨145, true, (23461/62500)⟩⟩, ⟨.polynomial 28, [2, 56], ⟨129, true, (5251/40000)⟩⟩, ⟨.polynomial 29, [37, 40], ⟨358, true, (200203/1000000)⟩⟩, ⟨.polynomial 78, [40, 51], ⟨357, true, (85469/500000)⟩⟩, ⟨.polynomial 30, [11], ⟨123, true, (309341/1000000)⟩⟩, ⟨.polynomial 31, [4], ⟨134, false, (39039/62500)⟩⟩, ⟨.polynomial 31, [9], ⟨145, false, (574959/1000000)⟩⟩, ⟨.polynomial 66, [9], ⟨345, false, (230327/500000)⟩⟩]
def state36 : List Endpoint := [⟨345, false, (230327/500000)⟩, ⟨145, false, (574959/1000000)⟩, ⟨134, false, (39039/62500)⟩, ⟨123, true, (309341/1000000)⟩, ⟨357, true, (85469/500000)⟩, ⟨358, true, (200203/1000000)⟩, ⟨129, true, (5251/40000)⟩, ⟨145, true, (23461/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 80, 88, 41, 35, 11, 37], ⟨146, true, (91521/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 81, 89, 42, 24, 46, 56], ⟨467, true, (143271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 82, 90, 43, 18, 46, 40], ⟨469, true, (193299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 83, 91, 44, 57, 33, 30], ⟨167, true, (129787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,4, true⟩, [68, 8, 88, 54, 97, 22, 70], ⟨47, false, (4631/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [69, 9, 89, 55, 69], ⟨237, false, (489051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [70, 10, 90, 56, 21, 68], ⟨247, false, (81987/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [71, 11, 91, 57, 47, 89, 84], ⟨478, true, (6661/62500)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (6661/62500)⟩, ⟨247, false, (81987/200000)⟩, ⟨237, false, (489051/1000000)⟩, ⟨47, false, (4631/12500)⟩, ⟨167, true, (129787/1000000)⟩, ⟨469, true, (193299/1000000)⟩, ⟨467, true, (143271/1000000)⟩, ⟨146, true, (91521/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [72, 12, 92, 58, 14, 17, 81], ⟨179, true, (151631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [72, 87, 34, 59, 100, 45, 98], ⟨17, true, (49947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,1, false⟩, [73, 88, 35, 60, 13, 68], ⟨137, false, (427733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [74, 89, 36, 61, 23, 16, 82], ⟨578, true, (17231/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [64, 36, 33, 96, 54, 102, 60], ⟨79, true, (17531/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [72, 41, 38, 32, 27, 90, 89], ⟨457, true, (83749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [16, 13, 40, 97, 78, 76, 99], ⟨256, false, (293981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [64, 13, 96, 98, 109, 108, 66], ⟨26, true, (27699/250000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (27699/250000)⟩, ⟨256, false, (293981/500000)⟩, ⟨457, true, (83749/500000)⟩, ⟨79, true, (17531/125000)⟩, ⟨578, true, (17231/100000)⟩, ⟨137, false, (427733/1000000)⟩, ⟨17, true, (49947/500000)⟩, ⟨179, true, (151631/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [65, 14, 97, 99, 34, 47], ⟨36, true, (108107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [66, 15, 98, 100, 53, 52, 7], ⟨16, true, (114189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [67, 16, 99, 101, 33, 68], ⟨236, true, (15619/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [68, 17, 100, 102, 52, 95, 91], ⟨569, true, (171/1600)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 42, 95, 6, 113, 112, 111], ⟨27, true, (29649/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 43, 96, 7, 36, 68, 24], ⟨237, true, (88793/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 44, 97, 8, 22, 24], ⟨347, false, (57859/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [80, 14, 52, 98, 41, 59, 40], ⟨37, true, (235011/1000000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (235011/1000000)⟩, ⟨347, false, (57859/125000)⟩, ⟨237, true, (88793/250000)⟩, ⟨27, true, (29649/250000)⟩, ⟨569, true, (171/1600)⟩, ⟨236, true, (15619/125000)⟩, ⟨16, true, (114189/1000000)⟩, ⟨36, true, (108107/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨37, true, (235011/1000000)⟩, ⟨347, false, (57859/125000)⟩, ⟨237, true, (88793/250000)⟩, ⟨27, true, (29649/250000)⟩, ⟨569, true, (171/1600)⟩, ⟨236, true, (15619/125000)⟩, ⟨16, true, (114189/1000000)⟩, ⟨36, true, (108107/1000000)⟩, ⟨26, true, (27699/250000)⟩, ⟨256, false, (293981/500000)⟩, ⟨457, true, (83749/500000)⟩, ⟨79, true, (17531/125000)⟩, ⟨578, true, (17231/100000)⟩, ⟨137, false, (427733/1000000)⟩, ⟨17, true, (49947/500000)⟩, ⟨179, true, (151631/1000000)⟩, ⟨478, true, (6661/62500)⟩, ⟨247, false, (81987/200000)⟩, ⟨237, false, (489051/1000000)⟩, ⟨47, false, (4631/12500)⟩, ⟨167, true, (129787/1000000)⟩, ⟨469, true, (193299/1000000)⟩, ⟨467, true, (143271/1000000)⟩, ⟨146, true, (91521/500000)⟩, ⟨345, false, (230327/500000)⟩, ⟨145, false, (574959/1000000)⟩, ⟨134, false, (39039/62500)⟩, ⟨123, true, (309341/1000000)⟩, ⟨357, true, (85469/500000)⟩, ⟨129, true, (5251/40000)⟩, ⟨389, true, (368841/1000000)⟩, ⟨249, true, (569939/1000000)⟩, ⟨278, true, (301603/1000000)⟩, ⟨689, true, (182841/1000000)⟩, ⟨157, true, (62239/500000)⟩, ⟨47, true, (134163/1000000)⟩, ⟨279, true, (30303/200000)⟩, ⟨136, true, (30763/200000)⟩, ⟨479, true, (31867/200000)⟩, ⟨137, true, (255301/1000000)⟩, ⟨46, true, (136597/1000000)⟩, ⟨127, false, (232927/500000)⟩, ⟨247, true, (259089/1000000)⟩, ⟨69, true, (386503/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 37, 43, 44, 46, 47, 49, 50, 53, 54, 56, 58, 63, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 15, 38, 61, 40, 6, 43], ⟨67, true, (164091/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 16, 39, 62, 61, 58, 34], ⟨678, true, (26879/250000)⟩⟩, ⟨.polynomial 86, [20, 43], ⟨123, false, (10214/15625)⟩⟩, ⟨.polynomial 79, [10, 43, 72], ⟨34, true, (42213/125000)⟩⟩, ⟨.polynomial 32, [4, 15, 68], ⟨39, true, (468259/1000000)⟩⟩, ⟨.polynomial 34, [4, 16, 61], ⟨69, true, (397339/1000000)⟩⟩, ⟨.polynomial 68, [11, 78, 75], ⟨234, true, (38869/125000)⟩⟩, ⟨.polynomial 35, [9, 77, 35], ⟨235, true, (61911/100000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (61911/100000)⟩, ⟨234, true, (38869/125000)⟩, ⟨69, true, (397339/1000000)⟩, ⟨39, true, (468259/1000000)⟩, ⟨34, true, (42213/125000)⟩, ⟨123, false, (10214/15625)⟩, ⟨678, true, (26879/250000)⟩, ⟨67, true, (164091/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [59, 10, 78], ⟨357, false, (304817/1000000)⟩⟩, ⟨.polynomial 36, [11, 45, 73], ⟨239, true, (599687/1000000)⟩⟩, ⟨.polynomial 36, [60, 12, 74], ⟨279, false, (304817/1000000)⟩⟩, ⟨.polynomial 0, [53, 81, 21], ⟨245, true, (519587/1000000)⟩⟩, ⟨.polynomial 37, [82, 44, 24], ⟨258, true, (566913/1000000)⟩⟩, ⟨.polynomial 87, [82, 50, 36], ⟨134, true, (429857/1000000)⟩⟩, ⟨.polynomial 39, [83, 81, 36], ⟨347, true, (329271/1000000)⟩⟩, ⟨.polynomial 40, [84, 80, 36], ⟨349, true, (379299/1000000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (379299/1000000)⟩, ⟨347, true, (329271/1000000)⟩, ⟨134, true, (429857/1000000)⟩, ⟨258, true, (566913/1000000)⟩, ⟨245, true, (519587/1000000)⟩, ⟨279, false, (304817/1000000)⟩, ⟨239, true, (599687/1000000)⟩, ⟨357, false, (304817/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [55, 80, 31], ⟨139, true, (124983/250000)⟩⟩, ⟨.polynomial 69, [84, 83, 15], ⟨378, true, (73379/250000)⟩⟩, ⟨.polynomial 42, [28, 79, 52], ⟨145, true, (24061/62500)⟩⟩, ⟨.polynomial 43, [80, 57, 34], ⟨149, true, (201983/500000)⟩⟩, ⟨.polynomial 70, [100, 49, 97, 10, 17], ⟨29, true, (12999/125000)⟩⟩, ⟨.polynomial 44, [48, 91, 23, 92, 72], ⟨127, true, (156701/1000000)⟩⟩, ⟨.polynomial 80, [18, 89, 22, 91, 23], ⟨36, true, (115069/1000000)⟩⟩, ⟨.polynomial 45, [16, 90, 25, 92, 24], ⟨236, true, (133837/1000000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (133837/1000000)⟩, ⟨36, true, (115069/1000000)⟩, ⟨127, true, (156701/1000000)⟩, ⟨29, true, (12999/125000)⟩, ⟨149, true, (201983/500000)⟩, ⟨145, true, (24061/62500)⟩, ⟨378, true, (73379/250000)⟩, ⟨139, true, (124983/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [17, 87, 12, 92, 48], ⟨248, true, (83837/500000)⟩⟩, ⟨.polynomial 3, [18, 86, 98, 10, 51], ⟨247, true, (270029/1000000)⟩⟩, ⟨.polynomial 81, [1, 88, 57, 89, 75], ⟨489, true, (99417/1000000)⟩⟩, ⟨.polynomial 4, [13, 90, 95, 8, 51], ⟨148, true, (20563/125000)⟩⟩, ⟨.polynomial 47, [16, 87, 99, 90, 53], ⟨259, true, (62339/500000)⟩⟩, ⟨.polynomial 88, [16, 91, 0, 92, 78], ⟨589, true, (46607/500000)⟩⟩, ⟨.polynomial 48, [107, 13, 105, 57, 77], ⟨13, true, (65379/500000)⟩⟩, ⟨.polynomial 89, [0, 11, 106, 17, 76], ⟨14, true, (13449/100000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (13449/100000)⟩, ⟨13, true, (65379/500000)⟩, ⟨589, true, (46607/500000)⟩, ⟨259, true, (62339/500000)⟩, ⟨148, true, (20563/125000)⟩, ⟨489, true, (99417/1000000)⟩, ⟨247, true, (270029/1000000)⟩, ⟨248, true, (83837/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 82, [49, 45, 34, 93, 17], ⟨127, false, (432203/1000000)⟩⟩, ⟨.polynomial 90, [22, 24, 103, 97, 35], ⟨579, false, (949/4000)⟩⟩, ⟨.polynomial 52, [18, 93, 17, 96, 78], ⟨359, true, (71031/500000)⟩⟩, ⟨.polynomial 83, [10, 29, 8, 43, 66, 109, 81], ⟨46, true, (149051/1000000)⟩⟩, ⟨.polynomial 53, [32, 106, 21, 114, 71, 28, 85], ⟨37, true, (30321/125000)⟩⟩, ⟨.polynomial 8, [23, 107, 98, 29, 22, 108, 86], ⟨137, true, (52253/200000)⟩⟩, ⟨.polynomial 9, [23, 9, 102, 26, 22, 108, 89], ⟨479, true, (165539/1000000)⟩⟩, ⟨.polynomial 10, [21, 10, 69, 109, 103, 26, 90], ⟨789, true, (41043/250000)⟩⟩]
def state44 : List Endpoint := [⟨789, true, (41043/250000)⟩, ⟨479, true, (165539/1000000)⟩, ⟨137, true, (52253/200000)⟩, ⟨37, true, (30321/125000)⟩, ⟨46, true, (149051/1000000)⟩, ⟨359, true, (71031/500000)⟩, ⟨579, false, (949/4000)⟩, ⟨127, false, (432203/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [101, 27, 56, 111, 12, 110, 89], ⟨178, true, (27477/200000)⟩⟩, ⟨.polynomial 11, [114, 108, 102, 17, 19, 110, 58], ⟨136, true, (81099/500000)⟩⟩, ⟨.polynomial 74, [120, 106, 112, 37, 45, 7, 92], ⟨57, true, (25013/250000)⟩⟩, ⟨.polynomial 91, [113, 73, 75, 8, 30, 107, 93], ⟨578, true, (86237/500000)⟩⟩, ⟨.polynomial 15, [114, 24, 102, 117, 15, 105, 69], ⟨279, true, (77079/500000)⟩⟩, ⟨.polynomial 75, [101, 26, 103, 68, 49, 106, 89], ⟨567, true, (54523/500000)⟩⟩, ⟨.polynomial 92, [123, 7, 121, 20, 25, 107, 65], ⟨129, true, (135443/1000000)⟩⟩, ⟨.polynomial 76, [16, 8, 122, 32, 42, 108, 92], ⟨47, true, (138863/1000000)⟩⟩]
def state45 : List Endpoint := [⟨47, true, (138863/1000000)⟩, ⟨129, true, (135443/1000000)⟩, ⟨567, true, (54523/500000)⟩, ⟨279, true, (77079/500000)⟩, ⟨578, true, (86237/500000)⟩, ⟨57, true, (25013/250000)⟩, ⟨136, true, (81099/500000)⟩, ⟨178, true, (27477/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨47, true, (138863/1000000)⟩, ⟨129, true, (135443/1000000)⟩, ⟨567, true, (54523/500000)⟩, ⟨279, true, (77079/500000)⟩, ⟨578, true, (86237/500000)⟩, ⟨57, true, (25013/250000)⟩, ⟨136, true, (81099/500000)⟩, ⟨178, true, (27477/200000)⟩, ⟨789, true, (41043/250000)⟩, ⟨479, true, (165539/1000000)⟩, ⟨137, true, (52253/200000)⟩, ⟨37, true, (30321/125000)⟩, ⟨46, true, (149051/1000000)⟩, ⟨359, true, (71031/500000)⟩, ⟨579, false, (949/4000)⟩, ⟨127, false, (432203/1000000)⟩, ⟨14, true, (13449/100000)⟩, ⟨13, true, (65379/500000)⟩, ⟨589, true, (46607/500000)⟩, ⟨148, true, (20563/125000)⟩, ⟨489, true, (99417/1000000)⟩, ⟨247, true, (270029/1000000)⟩, ⟨248, true, (83837/500000)⟩, ⟨236, true, (133837/1000000)⟩, ⟨36, true, (115069/1000000)⟩, ⟨29, true, (12999/125000)⟩, ⟨149, true, (201983/500000)⟩, ⟨378, true, (73379/250000)⟩, ⟨139, true, (124983/250000)⟩, ⟨349, true, (379299/1000000)⟩, ⟨347, true, (329271/1000000)⟩, ⟨239, true, (599687/1000000)⟩, ⟨357, false, (304817/1000000)⟩, ⟨235, true, (61911/100000)⟩, ⟨234, true, (38869/125000)⟩, ⟨69, true, (397339/1000000)⟩, ⟨347, false, (57859/125000)⟩, ⟨237, true, (88793/250000)⟩, ⟨27, true, (29649/250000)⟩, ⟨256, false, (293981/500000)⟩, ⟨457, true, (83749/500000)⟩, ⟨79, true, (17531/125000)⟩, ⟨17, true, (49947/500000)⟩, ⟨179, true, (151631/1000000)⟩, ⟨478, true, (6661/62500)⟩, ⟨247, false, (81987/200000)⟩, ⟨167, true, (129787/1000000)⟩, ⟨467, true, (143271/1000000)⟩, ⟨146, true, (91521/500000)⟩, ⟨345, false, (230327/500000)⟩, ⟨134, false, (39039/62500)⟩, ⟨123, true, (309341/1000000)⟩, ⟨357, true, (85469/500000)⟩, ⟨689, true, (182841/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 38, 39, 40, 41, 42, 49, 50, 51, 57, 58, 59, 62, 63, 64, 65, 68, 70, 71, 72, 74, 75, 76, 81, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 93, [55, 45, 51, 9, 31, 69, 30], ⟨129, false, (534139/1000000)⟩⟩, ⟨.polynomial 57, [52, 67, 29, 79, 2, 53, 60], ⟨157, true, (65349/500000)⟩⟩, ⟨.polynomial 84, [36, 48, 83, 77, 53, 49, 52], ⟨267, true, (49689/250000)⟩⟩, ⟨.polynomial 94, [20, 56, 31, 85, 86, 77, 66], ⟨168, true, (94183/1000000)⟩⟩, ⟨.polynomial 58, [30, 78, 32, 72, 33, 0, 54], ⟨689, true, (191773/1000000)⟩⟩, ⟨.polynomial 18, [39, 12, 86, 32, 56, 49, 55], ⟨278, true, (80153/250000)⟩⟩, ⟨.polynomial 59, [30, 18, 83], ⟨34, true, (1116/3125)⟩⟩, ⟨.polynomial 95, [18, 12, 59], ⟨35, true, (256779/500000)⟩⟩]
def state46 : List Endpoint := [⟨35, true, (256779/500000)⟩, ⟨34, true, (1116/3125)⟩, ⟨278, true, (80153/250000)⟩, ⟨689, true, (191773/1000000)⟩, ⟨168, true, (94183/1000000)⟩, ⟨267, true, (49689/250000)⟩, ⟨157, true, (65349/500000)⟩, ⟨129, false, (534139/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 19, [19, 49, 80], ⟨39, true, (59477/125000)⟩⟩, ⟨.polynomial 20, [9, 50, 18], ⟨49, true, (8893/20000)⟩⟩, ⟨.polynomial 61, [33, 90, 87], ⟨234, true, (319837/1000000)⟩⟩, ⟨.polynomial 23, [32, 89, 51], ⟨245, true, (530527/1000000)⟩⟩, ⟨.polynomial 77, [33, 15, 21], ⟨249, true, (294863/500000)⟩⟩, ⟨.polynomial 25, [91, 7, 17], ⟨258, true, (293043/500000)⟩⟩, ⟨.polynomial 62, [11, 17, 79], ⟨269, true, (222957/500000)⟩⟩, ⟨.polynomial 85, [92, 21, 63], ⟨134, true, (2739/6250)⟩⟩]
def state47 : List Endpoint := [⟨134, true, (2739/6250)⟩, ⟨269, true, (222957/500000)⟩, ⟨258, true, (293043/500000)⟩, ⟨249, true, (294863/500000)⟩, ⟨245, true, (530527/1000000)⟩, ⟨234, true, (319837/1000000)⟩, ⟨49, true, (8893/20000)⟩, ⟨39, true, (59477/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [68, 26, 14], ⟨135, true, (562901/1000000)⟩⟩, ⟨.polynomial 96, [49, 89, 31], ⟨359, false, (449067/1000000)⟩⟩, ⟨.polynomial 27, [28, 90, 61], ⟨139, true, (63237/125000)⟩⟩, ⟨.polynomial 64, [93, 92, 14], ⟨389, true, (377773/1000000)⟩⟩, ⟨.polynomial 65, [60, 89, 18], ⟨145, true, (97799/250000)⟩⟩, ⟨.polynomial 78, [51, 70], ⟨357, true, (181001/1000000)⟩⟩, ⟨.polynomial 97, [2, 4], ⟨358, true, (211941/1000000)⟩⟩, ⟨.polynomial 30, [12], ⟨123, true, (319837/1000000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (319837/1000000)⟩, ⟨358, true, (211941/1000000)⟩, ⟨357, true, (181001/1000000)⟩, ⟨145, true, (97799/250000)⟩, ⟨389, true, (377773/1000000)⟩, ⟨139, true, (63237/125000)⟩, ⟨359, false, (449067/1000000)⟩, ⟨135, true, (562901/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [3], ⟨134, false, (152201/250000)⟩⟩, ⟨.polynomial 31, [9], ⟨145, false, (3511/6250)⟩⟩, ⟨.polynomial 66, [9], ⟨345, false, (437099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [91, 101, 109, 51, 43, 11, 46], ⟨146, true, (2962/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 102, 110, 52, 28, 58, 72], ⟨467, true, (73887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [93, 103, 111, 53, 19, 58, 49], ⟨469, true, (10021/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [94, 104, 112, 54, 72, 40, 37], ⟨167, true, (66731/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [92, 40, 72, 31, 113, 99, 26], ⟨678, true, (109341/1000000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (109341/1000000)⟩, ⟨167, true, (66731/500000)⟩, ⟨469, true, (10021/50000)⟩, ⟨467, true, (73887/500000)⟩, ⟨146, true, (2962/15625)⟩, ⟨345, false, (437099/1000000)⟩, ⟨145, false, (3511/6250)⟩, ⟨134, false, (152201/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨678, true, (109341/1000000)⟩, ⟨167, true, (66731/500000)⟩, ⟨469, true, (10021/50000)⟩, ⟨467, true, (73887/500000)⟩, ⟨146, true, (2962/15625)⟩, ⟨345, false, (437099/1000000)⟩, ⟨145, false, (3511/6250)⟩, ⟨134, false, (152201/250000)⟩, ⟨123, true, (319837/1000000)⟩, ⟨358, true, (211941/1000000)⟩, ⟨357, true, (181001/1000000)⟩, ⟨389, true, (377773/1000000)⟩, ⟨139, true, (63237/125000)⟩, ⟨269, true, (222957/500000)⟩, ⟨258, true, (293043/500000)⟩, ⟨249, true, (294863/500000)⟩, ⟨245, true, (530527/1000000)⟩, ⟨234, true, (319837/1000000)⟩, ⟨39, true, (59477/125000)⟩, ⟨35, true, (256779/500000)⟩, ⟨34, true, (1116/3125)⟩, ⟨278, true, (80153/250000)⟩, ⟨689, true, (191773/1000000)⟩, ⟨267, true, (49689/250000)⟩, ⟨157, true, (65349/500000)⟩, ⟨129, false, (534139/1000000)⟩, ⟨47, true, (138863/1000000)⟩, ⟨129, true, (135443/1000000)⟩, ⟨567, true, (54523/500000)⟩, ⟨279, true, (77079/500000)⟩, ⟨136, true, (81099/500000)⟩, ⟨789, true, (41043/250000)⟩, ⟨479, true, (165539/1000000)⟩, ⟨137, true, (52253/200000)⟩, ⟨37, true, (30321/125000)⟩, ⟨46, true, (149051/1000000)⟩, ⟨359, true, (71031/500000)⟩, ⟨127, false, (432203/1000000)⟩, ⟨14, true, (13449/100000)⟩, ⟨13, true, (65379/500000)⟩, ⟨589, true, (46607/500000)⟩, ⟨247, true, (270029/1000000)⟩, ⟨248, true, (83837/500000)⟩, ⟨29, true, (12999/125000)⟩, ⟨235, true, (61911/100000)⟩, ⟨69, true, (397339/1000000)⟩, ⟨347, false, (57859/125000)⟩, ⟨237, true, (88793/250000)⟩, ⟨27, true, (29649/250000)⟩, ⟨256, false, (293981/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 53, 54, 57, 65, 67, 68, 69, 70, 71, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,4, true⟩, [56, 10, 73, 47, 82, 20, 57], ⟨47, false, (356191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [57, 11, 74, 48, 82, 20], ⟨57, true, (102049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [58, 12, 75, 49, 58], ⟨237, false, (119747/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [59, 13, 76, 50, 20, 57], ⟨247, false, (399417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [60, 14, 77, 51, 12, 78], ⟨127, true, (78999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [61, 15, 78, 52, 47, 76, 71], ⟨478, true, (110949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [62, 16, 79, 53, 33, 18, 68], ⟨179, true, (77099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [62, 74, 36, 54, 87, 46, 85], ⟨17, true, (10073/100000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (10073/100000)⟩, ⟨179, true, (77099/500000)⟩, ⟨478, true, (110949/1000000)⟩, ⟨127, true, (78999/500000)⟩, ⟨247, false, (399417/1000000)⟩, ⟨237, false, (119747/250000)⟩, ⟨57, true, (102049/1000000)⟩, ⟨47, false, (356191/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [63, 75, 37, 55, 22, 17, 48], ⟨578, true, (89197/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [58, 37, 32, 82, 52, 88, 54], ⟨79, true, (17897/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 41, 39, 31, 26, 76, 75], ⟨457, true, (174951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [57, 14, 81, 83, 94, 93, 59], ⟨26, true, (111739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [58, 15, 82, 84, 32, 46], ⟨36, true, (15061/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 16, 83, 85, 52, 51, 5], ⟨16, true, (117099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [60, 17, 84, 86, 31, 61], ⟨236, true, (67811/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [61, 18, 85, 87, 23, 91, 10], ⟨126, true, (131597/500000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (131597/500000)⟩, ⟨236, true, (67811/500000)⟩, ⟨16, true, (117099/1000000)⟩, ⟨36, true, (15061/125000)⟩, ⟨26, true, (111739/1000000)⟩, ⟨457, true, (174951/1000000)⟩, ⟨79, true, (17897/125000)⟩, ⟨578, true, (89197/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [62, 19, 86, 88, 52, 81, 77], ⟨569, true, (108663/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [23, 41, 81, 6, 34, 61, 25], ⟨237, true, (369381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 42, 82, 7, 23, 25], ⟨347, false, (87747/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [69, 12, 51, 83, 39, 58, 37], ⟨37, true, (247153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 13, 52, 84, 55, 6, 65], ⟨67, true, (85469/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [71, 14, 53, 85, 96, 5, 34], ⟨267, true, (19897/100000)⟩⟩, ⟨.polynomial 86, [19, 59], ⟨123, false, (125009/200000)⟩⟩, ⟨.polynomial 79, [10, 58, 95], ⟨34, true, (362539/1000000)⟩⟩]
def state52 : List Endpoint := [⟨34, true, (362539/1000000)⟩, ⟨123, false, (125009/200000)⟩, ⟨267, true, (19897/100000)⟩, ⟨67, true, (85469/500000)⟩, ⟨37, true, (247153/1000000)⟩, ⟨347, false, (87747/200000)⟩, ⟨237, true, (369381/1000000)⟩, ⟨569, true, (108663/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨34, true, (362539/1000000)⟩, ⟨123, false, (125009/200000)⟩, ⟨267, true, (19897/100000)⟩, ⟨67, true, (85469/500000)⟩, ⟨37, true, (247153/1000000)⟩, ⟨347, false, (87747/200000)⟩, ⟨237, true, (369381/1000000)⟩, ⟨569, true, (108663/1000000)⟩, ⟨236, true, (67811/500000)⟩, ⟨26, true, (111739/1000000)⟩, ⟨457, true, (174951/1000000)⟩, ⟨79, true, (17897/125000)⟩, ⟨578, true, (89197/500000)⟩, ⟨179, true, (77099/500000)⟩, ⟨478, true, (110949/1000000)⟩, ⟨247, false, (399417/1000000)⟩, ⟨57, true, (102049/1000000)⟩, ⟨47, false, (356191/1000000)⟩, ⟨678, true, (109341/1000000)⟩, ⟨167, true, (66731/500000)⟩, ⟨469, true, (10021/50000)⟩, ⟨467, true, (73887/500000)⟩, ⟨146, true, (2962/15625)⟩, ⟨345, false, (437099/1000000)⟩, ⟨145, false, (3511/6250)⟩, ⟨134, false, (152201/250000)⟩, ⟨123, true, (319837/1000000)⟩, ⟨357, true, (181001/1000000)⟩, ⟨389, true, (377773/1000000)⟩, ⟨249, true, (294863/500000)⟩, ⟨278, true, (80153/250000)⟩, ⟨689, true, (191773/1000000)⟩, ⟨157, true, (65349/500000)⟩, ⟨129, false, (534139/1000000)⟩, ⟨47, true, (138863/1000000)⟩, ⟨129, true, (135443/1000000)⟩, ⟨279, true, (77079/500000)⟩, ⟨136, true, (81099/500000)⟩, ⟨479, true, (165539/1000000)⟩, ⟨137, true, (52253/200000)⟩, ⟨247, true, (270029/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 39, 45, 46, 48, 49, 50, 51, 53, 54, 56, 57, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 98, [4, 16, 27], ⟨35, true, (530203/1000000)⟩⟩, ⟨.polynomial 32, [5, 12, 59], ⟨39, true, (483329/1000000)⟩⟩, ⟨.polynomial 34, [5, 13, 53], ⟨69, true, (203557/500000)⟩⟩, ⟨.polynomial 68, [11, 69, 66], ⟨234, true, (160811/500000)⟩⟩, ⟨.polynomial 35, [10, 68, 31], ⟨235, true, (321691/500000)⟩⟩, ⟨.polynomial 35, [52, 11, 69], ⟨357, false, (18163/62500)⟩⟩, ⟨.polynomial 36, [12, 42, 64], ⟨239, true, (616539/1000000)⟩⟩, ⟨.polynomial 36, [53, 13, 65], ⟨279, false, (18163/62500)⟩⟩]
def state53 : List Endpoint := [⟨279, false, (18163/62500)⟩, ⟨239, true, (616539/1000000)⟩, ⟨357, false, (18163/62500)⟩, ⟨235, true, (321691/500000)⟩, ⟨234, true, (160811/500000)⟩, ⟨69, true, (203557/500000)⟩, ⟨39, true, (483329/1000000)⟩, ⟨35, true, (530203/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [48, 72, 18], ⟨245, true, (26899/50000)⟩⟩, ⟨.polynomial 37, [73, 39, 21], ⟨258, true, (296003/500000)⟩⟩, ⟨.polynomial 38, [12, 46, 61], ⟨269, true, (27883/62500)⟩⟩, ⟨.polynomial 87, [74, 48, 33], ⟨134, true, (222383/500000)⟩⟩, ⟨.polynomial 39, [75, 73, 33], ⟨347, true, (166887/500000)⟩⟩, ⟨.polynomial 40, [76, 72, 33], ⟨349, true, (19321/50000)⟩⟩, ⟨.polynomial 41, [53, 72, 27], ⟨139, true, (508463/1000000)⟩⟩, ⟨.polynomial 69, [76, 75, 33], ⟨378, true, (295341/1000000)⟩⟩]
def state54 : List Endpoint := [⟨378, true, (295341/1000000)⟩, ⟨139, true, (508463/1000000)⟩, ⟨349, true, (19321/50000)⟩, ⟨347, true, (166887/500000)⟩, ⟨134, true, (222383/500000)⟩, ⟨269, true, (27883/62500)⟩, ⟨258, true, (296003/500000)⟩, ⟨245, true, (26899/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [26, 71, 48], ⟨145, true, (398649/1000000)⟩⟩, ⟨.polynomial 43, [72, 55, 30], ⟨149, true, (412737/1000000)⟩⟩, ⟨.polynomial 70, [92, 53, 89, 11, 19], ⟨29, true, (55943/500000)⟩⟩, ⟨.polynomial 44, [45, 83, 25, 84, 66], ⟨127, true, (81369/500000)⟩⟩, ⟨.polynomial 80, [20, 81, 24, 83, 25], ⟨36, true, (64619/500000)⟩⟩, ⟨.polynomial 45, [17, 82, 27, 84, 26], ⟨236, true, (73237/500000)⟩⟩, ⟨.polynomial 73, [18, 79, 13, 84, 45], ⟨248, true, (91447/500000)⟩⟩, ⟨.polynomial 3, [19, 78, 90, 10, 48], ⟨247, true, (56363/200000)⟩⟩]
def state55 : List Endpoint := [⟨247, true, (56363/200000)⟩, ⟨248, true, (91447/500000)⟩, ⟨236, true, (73237/500000)⟩, ⟨36, true, (64619/500000)⟩, ⟨127, true, (81369/500000)⟩, ⟨29, true, (55943/500000)⟩, ⟨149, true, (412737/1000000)⟩, ⟨145, true, (398649/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 3, [39, 49, 20, 79, 11], ⟨124, false, (638923/1000000)⟩⟩, ⟨.polynomial 81, [2, 81, 54, 82, 70], ⟨489, true, (20827/200000)⟩⟩, ⟨.polynomial 4, [14, 83, 88, 9, 49], ⟨148, true, (3589/20000)⟩⟩, ⟨.polynomial 99, [99, 54, 26, 91, 74], ⟨57, true, (20821/200000)⟩⟩, ⟨.polynomial 47, [19, 81, 93, 84, 52], ⟨259, true, (32663/250000)⟩⟩, ⟨.polynomial 88, [19, 85, 0, 86, 74], ⟨589, true, (97401/1000000)⟩⟩, ⟨.polynomial 48, [101, 15, 99, 56, 63], ⟨13, true, (18027/125000)⟩⟩, ⟨.polynomial 89, [0, 13, 100, 19, 73], ⟨14, true, (36553/250000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (36553/250000)⟩, ⟨13, true, (18027/125000)⟩, ⟨589, true, (97401/1000000)⟩, ⟨259, true, (32663/250000)⟩, ⟨57, true, (20821/200000)⟩, ⟨148, true, (3589/20000)⟩, ⟨489, true, (20827/200000)⟩, ⟨124, false, (638923/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 90, [24, 26, 96, 90, 38], ⟨579, false, (10261/50000)⟩⟩, ⟨.polynomial 52, [19, 86, 18, 89, 74], ⟨359, true, (144591/1000000)⟩⟩, ⟨.polynomial 83, [11, 31, 8, 43, 63, 102, 77], ⟨46, true, (80399/500000)⟩⟩, ⟨.polynomial 53, [35, 99, 22, 107, 69, 30, 80], ⟨37, true, (128033/500000)⟩⟩, ⟨.polynomial 8, [24, 100, 91, 31, 23, 101, 81], ⟨137, true, (53637/200000)⟩⟩, ⟨.polynomial 9, [24, 8, 95, 28, 23, 101, 84], ⟨479, true, (43021/250000)⟩⟩, ⟨.polynomial 10, [22, 9, 66, 102, 96, 28, 85], ⟨789, true, (8551/50000)⟩⟩, ⟨.polynomial 54, [94, 29, 53, 104, 12, 103, 84], ⟨178, true, (144373/1000000)⟩⟩]
def state57 : List Endpoint := [⟨178, true, (144373/1000000)⟩, ⟨789, true, (8551/50000)⟩, ⟨479, true, (43021/250000)⟩, ⟨137, true, (53637/200000)⟩, ⟨37, true, (128033/500000)⟩, ⟨46, true, (80399/500000)⟩, ⟨359, true, (144591/1000000)⟩, ⟨579, false, (10261/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 11, [107, 101, 95, 18, 20, 103, 55], ⟨136, true, (170817/1000000)⟩⟩, ⟨.polynomial 91, [105, 69, 71, 7, 31, 99, 87], ⟨578, true, (9067/50000)⟩⟩, ⟨.polynomial 15, [106, 24, 94, 109, 13, 97, 66], ⟨279, true, (160221/1000000)⟩⟩, ⟨.polynomial 92, [114, 5, 112, 19, 24, 98, 60], ⟨129, true, (36931/250000)⟩⟩, ⟨.polynomial 76, [13, 6, 113, 31, 42, 99, 86], ⟨47, true, (73049/500000)⟩⟩, ⟨.polynomial 93, [87, 60, 71, 7, 38, 100, 32], ⟨129, false, (61127/125000)⟩⟩, ⟨.polynomial 57, [72, 98, 31, 110, 2, 73, 92], ⟨157, true, (137811/1000000)⟩⟩, ⟨.polynomial 84, [43, 66, 114, 108, 73, 68, 72], ⟨267, true, (53243/250000)⟩⟩]
def state58 : List Endpoint := [⟨267, true, (53243/250000)⟩, ⟨157, true, (137811/1000000)⟩, ⟨129, false, (61127/125000)⟩, ⟨47, true, (73049/500000)⟩, ⟨129, true, (36931/250000)⟩, ⟨279, true, (160221/1000000)⟩, ⟨578, true, (9067/50000)⟩, ⟨136, true, (170817/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨267, true, (53243/250000)⟩, ⟨157, true, (137811/1000000)⟩, ⟨129, false, (61127/125000)⟩, ⟨47, true, (73049/500000)⟩, ⟨129, true, (36931/250000)⟩, ⟨279, true, (160221/1000000)⟩, ⟨578, true, (9067/50000)⟩, ⟨136, true, (170817/1000000)⟩, ⟨178, true, (144373/1000000)⟩, ⟨789, true, (8551/50000)⟩, ⟨479, true, (43021/250000)⟩, ⟨137, true, (53637/200000)⟩, ⟨37, true, (128033/500000)⟩, ⟨46, true, (80399/500000)⟩, ⟨579, false, (10261/50000)⟩, ⟨14, true, (36553/250000)⟩, ⟨13, true, (18027/125000)⟩, ⟨589, true, (97401/1000000)⟩, ⟨57, true, (20821/200000)⟩, ⟨148, true, (3589/20000)⟩, ⟨489, true, (20827/200000)⟩, ⟨124, false, (638923/1000000)⟩, ⟨247, true, (56363/200000)⟩, ⟨248, true, (91447/500000)⟩, ⟨236, true, (73237/500000)⟩, ⟨36, true, (64619/500000)⟩, ⟨29, true, (55943/500000)⟩, ⟨149, true, (412737/1000000)⟩, ⟨378, true, (295341/1000000)⟩, ⟨139, true, (508463/1000000)⟩, ⟨349, true, (19321/50000)⟩, ⟨347, true, (166887/500000)⟩, ⟨269, true, (27883/62500)⟩, ⟨245, true, (26899/50000)⟩, ⟨357, false, (18163/62500)⟩, ⟨235, true, (321691/500000)⟩, ⟨234, true, (160811/500000)⟩, ⟨347, false, (87747/200000)⟩, ⟨237, true, (369381/1000000)⟩, ⟨569, true, (108663/1000000)⟩, ⟨457, true, (174951/1000000)⟩, ⟨79, true, (17897/125000)⟩, ⟨179, true, (77099/500000)⟩, ⟨478, true, (110949/1000000)⟩, ⟨146, true, (2962/15625)⟩, ⟨345, false, (437099/1000000)⟩, ⟨134, false, (152201/250000)⟩, ⟨123, true, (319837/1000000)⟩, ⟨357, true, (181001/1000000)⟩, ⟨689, true, (191773/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 37, 39, 42, 43, 44, 53, 54, 55, 58, 59, 61, 62, 70, 71, 73, 74, 75, 79, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 94, [16, 49, 29, 77, 78, 69, 58], ⟨168, true, (49797/500000)⟩⟩, ⟨.polynomial 58, [28, 70, 30, 64, 31, 0, 47], ⟨689, true, (40787/200000)⟩⟩, ⟨.polynomial 100, [35, 0, 68, 34, 25, 41, 55], ⟨469, true, (8153/40000)⟩⟩, ⟨.polynomial 18, [39, 11, 79, 31, 50, 46, 49], ⟨278, true, (340449/1000000)⟩⟩, ⟨.polynomial 59, [29, 17, 76], ⟨34, true, (95759/250000)⟩⟩, ⟨.polynomial 95, [17, 23, 53], ⟨35, true, (135293/250000)⟩⟩, ⟨.polynomial 20, [9, 47, 16], ⟨49, true, (230679/500000)⟩⟩, ⟨.polynomial 61, [31, 82, 79], ⟨234, true, (166237/500000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (166237/500000)⟩, ⟨49, true, (230679/500000)⟩, ⟨35, true, (135293/250000)⟩, ⟨34, true, (95759/250000)⟩, ⟨278, true, (340449/1000000)⟩, ⟨469, true, (8153/40000)⟩, ⟨689, true, (40787/200000)⟩, ⟨168, true, (49797/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 23, [30, 81, 48], ⟨245, true, (274883/500000)⟩⟩, ⟨.polynomial 77, [31, 14, 19], ⟨249, true, (15353/25000)⟩⟩, ⟨.polynomial 25, [83, 6, 16], ⟨258, true, (614789/1000000)⟩⟩, ⟨.polynomial 62, [11, 16, 71], ⟨269, true, (466193/1000000)⟩⟩, ⟨.polynomial 101, [43, 46, 52], ⟨345, true, (218117/1000000)⟩⟩, ⟨.polynomial 85, [85, 20, 57], ⟨134, true, (90677/200000)⟩⟩, ⟨.polynomial 26, [86, 82, 11], ⟨349, true, (15593/40000)⟩⟩, ⟨.polynomial 63, [63, 26, 16], ⟨135, true, (586997/1000000)⟩⟩]
def state60 : List Endpoint := [⟨135, true, (586997/1000000)⟩, ⟨349, true, (15593/40000)⟩, ⟨134, true, (90677/200000)⟩, ⟨345, true, (218117/1000000)⟩, ⟨269, true, (466193/1000000)⟩, ⟨258, true, (614789/1000000)⟩, ⟨249, true, (15353/25000)⟩, ⟨245, true, (274883/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 96, [50, 83, 30], ⟨359, false, (100707/250000)⟩⟩, ⟨.polynomial 27, [28, 84, 59], ⟨139, true, (515383/1000000)⟩⟩, ⟨.polynomial 64, [87, 86, 16], ⟨389, true, (77987/200000)⟩⟩, ⟨.polynomial 65, [59, 83, 20], ⟨145, true, (202881/500000)⟩⟩, ⟨.polynomial 78, [51, 65], ⟨357, true, (191161/1000000)⟩⟩, ⟨.polynomial 97, [2, 4], ⟨358, true, (236389/1000000)⟩⟩, ⟨.polynomial 30, [14], ⟨123, true, (166237/500000)⟩⟩, ⟨.polynomial 31, [3], ⟨134, false, (297119/500000)⟩⟩]
def state61 : List Endpoint := [⟨134, false, (297119/500000)⟩, ⟨123, true, (166237/500000)⟩, ⟨358, true, (236389/1000000)⟩, ⟨357, true, (191161/1000000)⟩, ⟨145, true, (202881/500000)⟩, ⟨389, true, (77987/200000)⟩, ⟨139, true, (515383/1000000)⟩, ⟨359, false, (100707/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 31, [10], ⟨145, false, (109323/200000)⟩⟩, ⟨.polynomial 66, [12], ⟨135, false, (781883/1000000)⟩⟩, ⟨.polynomial 66, [10], ⟨345, false, (413003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [86, 96, 104, 52, 42, 13, 46], ⟨146, true, (101653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 97, 105, 53, 31, 59, 71], ⟨467, true, (152631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [88, 98, 106, 54, 22, 14, 49], ⟨469, true, (104007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,4, true⟩, [86, 9, 103, 68, 112, 25, 87], ⟨47, false, (42689/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [87, 10, 104, 69, 112, 25], ⟨57, true, (26907/250000)⟩⟩]
def state62 : List Endpoint := [⟨57, true, (26907/250000)⟩, ⟨47, false, (42689/125000)⟩, ⟨469, true, (104007/500000)⟩, ⟨467, true, (152631/1000000)⟩, ⟨146, true, (101653/500000)⟩, ⟨345, false, (413003/1000000)⟩, ⟨135, false, (781883/1000000)⟩, ⟨145, false, (109323/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨57, true, (26907/250000)⟩, ⟨47, false, (42689/125000)⟩, ⟨469, true, (104007/500000)⟩, ⟨467, true, (152631/1000000)⟩, ⟨146, true, (101653/500000)⟩, ⟨345, false, (413003/1000000)⟩, ⟨135, false, (781883/1000000)⟩, ⟨145, false, (109323/200000)⟩, ⟨134, false, (297119/500000)⟩, ⟨123, true, (166237/500000)⟩, ⟨358, true, (236389/1000000)⟩, ⟨357, true, (191161/1000000)⟩, ⟨389, true, (77987/200000)⟩, ⟨139, true, (515383/1000000)⟩, ⟨345, true, (218117/1000000)⟩, ⟨269, true, (466193/1000000)⟩, ⟨258, true, (614789/1000000)⟩, ⟨249, true, (15353/25000)⟩, ⟨245, true, (274883/500000)⟩, ⟨234, true, (166237/500000)⟩, ⟨49, true, (230679/500000)⟩, ⟨35, true, (135293/250000)⟩, ⟨34, true, (95759/250000)⟩, ⟨278, true, (340449/1000000)⟩, ⟨689, true, (40787/200000)⟩, ⟨168, true, (49797/500000)⟩, ⟨157, true, (137811/1000000)⟩, ⟨129, false, (61127/125000)⟩, ⟨47, true, (73049/500000)⟩, ⟨129, true, (36931/250000)⟩, ⟨279, true, (160221/1000000)⟩, ⟨136, true, (170817/1000000)⟩, ⟨789, true, (8551/50000)⟩, ⟨479, true, (43021/250000)⟩, ⟨137, true, (53637/200000)⟩, ⟨37, true, (128033/500000)⟩, ⟨46, true, (80399/500000)⟩, ⟨13, true, (18027/125000)⟩, ⟨589, true, (97401/1000000)⟩, ⟨124, false, (638923/1000000)⟩, ⟨247, true, (56363/200000)⟩, ⟨29, true, (55943/500000)⟩, ⟨235, true, (321691/500000)⟩, ⟨347, false, (87747/200000)⟩, ⟨237, true, (369381/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 48, 49, 53, 54, 58, 67, 69, 70, 82, 83, 84, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [50, 11, 65, 44, 50], ⟨237, false, (117207/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [51, 12, 66, 45, 20, 49], ⟨247, false, (388547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [52, 13, 67, 46, 11, 8], ⟨137, false, (402413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [53, 14, 68, 47, 32, 16, 57], ⟨179, true, (7953/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [53, 63, 34, 48, 76, 41, 74], ⟨17, true, (103897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [54, 64, 35, 49, 23, 19, 62], ⟨457, true, (44009/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [55, 65, 36, 50, 22, 16, 44], ⟨578, true, (47719/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [55, 1, 72, 47, 48, 27, 78], ⟨79, true, (73733/500000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (73733/500000)⟩, ⟨578, true, (47719/250000)⟩, ⟨457, true, (44009/250000)⟩, ⟨17, true, (103897/1000000)⟩, ⟨179, true, (7953/50000)⟩, ⟨137, false, (402413/1000000)⟩, ⟨247, false, (388547/1000000)⟩, ⟨237, false, (117207/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 40, 38, 31, 26, 66, 65], ⟨457, true, (182123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [52, 12, 71, 73, 31, 44], ⟨36, true, (8467/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [53, 13, 72, 74, 29, 54], ⟨236, true, (74387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 37, 67, 2, 33, 32, 48], ⟨37, true, (271963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [19, 38, 68, 3, 31, 54, 21], ⟨237, true, (385371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 39, 69, 4, 18, 21], ⟨347, false, (206793/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 10, 47, 70, 69, 39, 38], ⟨678, true, (22579/200000)⟩⟩, ⟨.polynomial 79, [5, 51, 79], ⟨34, true, (38927/100000)⟩⟩]
def state64 : List Endpoint := [⟨34, true, (38927/100000)⟩, ⟨678, true, (22579/200000)⟩, ⟨347, false, (206793/500000)⟩, ⟨237, true, (385371/1000000)⟩, ⟨37, true, (271963/1000000)⟩, ⟨236, true, (74387/500000)⟩, ⟨36, true, (8467/62500)⟩, ⟨457, true, (182123/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 32, [4, 8, 75], ⟨39, true, (512429/1000000)⟩⟩, ⟨.polynomial 67, [45, 17, 8], ⟨45, true, (435849/1000000)⟩⟩, ⟨.polynomial 68, [7, 85, 82], ⟨234, true, (167387/500000)⟩⟩, ⟨.polynomial 35, [6, 84, 30], ⟨235, true, (167383/250000)⟩⟩, ⟨.polynomial 35, [70, 7, 85], ⟨357, false, (137309/500000)⟩⟩, ⟨.polynomial 0, [61, 86, 12], ⟨245, true, (278469/500000)⟩⟩, ⟨.polynomial 37, [87, 45, 15], ⟨258, true, (24973/40000)⟩⟩, ⟨.polynomial 87, [87, 54, 27], ⟨134, true, (467123/1000000)⟩⟩]
def state65 : List Endpoint := [⟨134, true, (467123/1000000)⟩, ⟨258, true, (24973/40000)⟩, ⟨245, true, (278469/500000)⟩, ⟨357, false, (137309/500000)⟩, ⟨235, true, (167383/250000)⟩, ⟨234, true, (167387/500000)⟩, ⟨45, true, (435849/1000000)⟩, ⟨39, true, (512429/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨134, true, (467123/1000000)⟩, ⟨258, true, (24973/40000)⟩, ⟨245, true, (278469/500000)⟩, ⟨357, false, (137309/500000)⟩, ⟨235, true, (167383/250000)⟩, ⟨234, true, (167387/500000)⟩, ⟨45, true, (435849/1000000)⟩, ⟨39, true, (512429/1000000)⟩, ⟨34, true, (38927/100000)⟩, ⟨678, true, (22579/200000)⟩, ⟨347, false, (206793/500000)⟩, ⟨237, true, (385371/1000000)⟩, ⟨37, true, (271963/1000000)⟩, ⟨457, true, (182123/1000000)⟩, ⟨17, true, (103897/1000000)⟩, ⟨179, true, (7953/50000)⟩, ⟨137, false, (402413/1000000)⟩, ⟨247, false, (388547/1000000)⟩, ⟨237, false, (117207/250000)⟩, ⟨47, false, (42689/125000)⟩, ⟨469, true, (104007/500000)⟩, ⟨467, true, (152631/1000000)⟩, ⟨146, true, (101653/500000)⟩, ⟨345, false, (413003/1000000)⟩, ⟨145, false, (109323/200000)⟩, ⟨134, false, (297119/500000)⟩, ⟨123, true, (166237/500000)⟩, ⟨357, true, (191161/1000000)⟩, ⟨389, true, (77987/200000)⟩, ⟨269, true, (466193/1000000)⟩, ⟨249, true, (15353/25000)⟩, ⟨157, true, (137811/1000000)⟩, ⟨129, false, (61127/125000)⟩, ⟨129, true, (36931/250000)⟩, ⟨479, true, (43021/250000)⟩, ⟨137, true, (53637/200000)⟩, ⟨124, false, (638923/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 39, 41, 50, 51, 53, 57, 58, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 39, [55, 53, 21], ⟨347, true, (338631/1000000)⟩⟩, ⟨.polynomial 40, [56, 52, 21], ⟨349, true, (197007/500000)⟩⟩, ⟨.polynomial 41, [37, 52, 17], ⟨139, true, (104049/200000)⟩⟩, ⟨.polynomial 69, [56, 55, 12], ⟨378, true, (59779/200000)⟩⟩, ⟨.polynomial 42, [17, 51, 35], ⟨145, true, (206467/500000)⟩⟩, ⟨.polynomial 43, [52, 39, 20], ⟨149, true, (26509/62500)⟩⟩, ⟨.polynomial 102, [70, 39, 68, 36, 42], ⟨29, true, (63269/500000)⟩⟩, ⟨.polynomial 44, [33, 63, 18, 64, 48], ⟨127, true, (84817/500000)⟩⟩]
def state66 : List Endpoint := [⟨127, true, (84817/500000)⟩, ⟨29, true, (63269/500000)⟩, ⟨149, true, (26509/62500)⟩, ⟨145, true, (206467/500000)⟩, ⟨378, true, (59779/200000)⟩, ⟨139, true, (104049/200000)⟩, ⟨349, true, (197007/500000)⟩, ⟨347, true, (338631/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 80, [16, 61, 20, 63, 18], ⟨36, true, (74343/500000)⟩⟩, ⟨.polynomial 45, [14, 62, 20, 64, 19], ⟨236, true, (161933/1000000)⟩⟩, ⟨.polynomial 72, [18, 59, 16, 64, 33], ⟨48, true, (929/5000)⟩⟩, ⟨.polynomial 3, [16, 58, 70, 10, 36], ⟨247, true, (294251/1000000)⟩⟩, ⟨.polynomial 4, [12, 61, 66, 7, 35], ⟨148, true, (198171/1000000)⟩⟩, ⟨.polynomial 103, [12, 62, 67, 26, 36], ⟨478, true, (117263/1000000)⟩⟩, ⟨.polynomial 47, [16, 59, 71, 62, 38], ⟨259, true, (68749/500000)⟩⟩, ⟨.polynomial 48, [77, 12, 76, 41, 47], ⟨13, true, (20271/125000)⟩⟩]
def state67 : List Endpoint := [⟨13, true, (20271/125000)⟩, ⟨259, true, (68749/500000)⟩, ⟨478, true, (117263/1000000)⟩, ⟨148, true, (198171/1000000)⟩, ⟨247, true, (294251/1000000)⟩, ⟨48, true, (929/5000)⟩, ⟨236, true, (161933/1000000)⟩, ⟨36, true, (74343/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 89, [0, 10, 77, 16, 53], ⟨14, true, (40661/250000)⟩⟩, ⟨.polynomial 49, [29, 64, 31, 16, 33], ⟨47, true, (150281/1000000)⟩⟩, ⟨.polynomial 104, [6, 45, 74, 17, 36], ⟨457, true, (187151/1000000)⟩⟩, ⟨.polynomial 82, [36, 35, 30, 66, 18], ⟨127, false, (71179/200000)⟩⟩, ⟨.polynomial 53, [28, 76, 19, 83, 2, 24, 59], ⟨37, true, (138571/500000)⟩⟩, ⟨.polynomial 8, [21, 77, 68, 25, 20, 78, 60], ⟨137, true, (276491/1000000)⟩⟩, ⟨.polynomial 9, [21, 7, 72, 24, 20, 78, 63], ⟨479, true, (35857/200000)⟩⟩, ⟨.polynomial 10, [19, 8, 51, 79, 73, 24, 64], ⟨789, true, (22481/125000)⟩⟩]
def state68 : List Endpoint := [⟨789, true, (22481/125000)⟩, ⟨479, true, (35857/200000)⟩, ⟨137, true, (276491/1000000)⟩, ⟨37, true, (138571/500000)⟩, ⟨127, false, (71179/200000)⟩, ⟨457, true, (187151/1000000)⟩, ⟨47, true, (150281/1000000)⟩, ⟨14, true, (40661/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 54, [71, 25, 10, 81, 11, 80, 63], ⟨178, true, (153551/1000000)⟩⟩, ⟨.polynomial 105, [71, 18, 85, 55, 14, 54, 63], ⟨46, true, (177411/1000000)⟩⟩, ⟨.polynomial 11, [85, 79, 73, 16, 18, 81, 43], ⟨136, true, (180947/1000000)⟩⟩, ⟨.polynomial 15, [83, 21, 71, 86, 12, 74, 51], ⟨279, true, (83883/500000)⟩⟩, ⟨.polynomial 92, [90, 5, 89, 16, 21, 75, 47], ⟨129, true, (163411/1000000)⟩⟩, ⟨.polynomial 76, [13, 6, 90, 28, 36, 76, 66], ⟨47, true, (39211/250000)⟩⟩, ⟨.polynomial 57, [56, 74, 27, 86, 1, 57, 70], ⟨157, true, (73401/500000)⟩⟩, ⟨.polynomial 18, [36, 6, 90, 27, 57, 17, 56], ⟨278, true, (365591/1000000)⟩⟩]
def state69 : List Endpoint := [⟨278, true, (365591/1000000)⟩, ⟨157, true, (73401/500000)⟩, ⟨47, true, (39211/250000)⟩, ⟨129, true, (163411/1000000)⟩, ⟨279, true, (83883/500000)⟩, ⟨136, true, (180947/1000000)⟩, ⟨46, true, (177411/1000000)⟩, ⟨178, true, (153551/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨278, true, (365591/1000000)⟩, ⟨157, true, (73401/500000)⟩, ⟨47, true, (39211/250000)⟩, ⟨129, true, (163411/1000000)⟩, ⟨279, true, (83883/500000)⟩, ⟨136, true, (180947/1000000)⟩, ⟨46, true, (177411/1000000)⟩, ⟨789, true, (22481/125000)⟩, ⟨479, true, (35857/200000)⟩, ⟨137, true, (276491/1000000)⟩, ⟨37, true, (138571/500000)⟩, ⟨127, false, (71179/200000)⟩, ⟨457, true, (187151/1000000)⟩, ⟨14, true, (40661/250000)⟩, ⟨478, true, (117263/1000000)⟩, ⟨148, true, (198171/1000000)⟩, ⟨247, true, (294251/1000000)⟩, ⟨236, true, (161933/1000000)⟩, ⟨36, true, (74343/500000)⟩, ⟨347, true, (338631/1000000)⟩, ⟨357, false, (137309/500000)⟩, ⟨235, true, (167383/250000)⟩, ⟨237, true, (385371/1000000)⟩, ⟨179, true, (7953/50000)⟩, ⟨237, false, (117207/250000)⟩, ⟨146, true, (101653/500000)⟩, ⟨345, false, (413003/1000000)⟩, ⟨357, true, (191161/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 31, 35, 36, 43, 47, 50, 54, 55, 59, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 59, [18, 6, 42], ⟨34, true, (419097/1000000)⟩⟩, ⟨.polynomial 61, [18, 46, 43], ⟨234, true, (347933/1000000)⟩⟩, ⟨.polynomial 106, [26, 13, 11], ⟨123, false, (68529/125000)⟩⟩, ⟨.polynomial 23, [19, 46, 15], ⟨245, true, (287201/500000)⟩⟩, ⟨.polynomial 101, [23, 24, 16], ⟨345, true, (62791/250000)⟩⟩, ⟨.polynomial 85, [47, 10, 30], ⟨134, true, (477253/1000000)⟩⟩, ⟨.polynomial 63, [33, 15, 7], ⟨135, true, (307227/500000)⟩⟩, ⟨.polynomial 27, [16, 46, 30], ⟨139, true, (528551/1000000)⟩⟩]
def state70 : List Endpoint := [⟨139, true, (528551/1000000)⟩, ⟨135, true, (307227/500000)⟩, ⟨134, true, (477253/1000000)⟩, ⟨345, true, (62791/250000)⟩, ⟨245, true, (287201/500000)⟩, ⟨123, false, (68529/125000)⟩, ⟨234, true, (347933/1000000)⟩, ⟨34, true, (419097/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 65, [20, 44, 9], ⟨145, true, (426953/1000000)⟩⟩, ⟨.polynomial 78, [28, 35], ⟨357, true, (201919/1000000)⟩⟩, ⟨.polynomial 30, [8], ⟨123, true, (347933/1000000)⟩⟩, ⟨.polynomial 30, [8], ⟨234, false, (68529/125000)⟩⟩, ⟨.polynomial 31, [3], ⟨134, false, (573047/1000000)⟩⟩, ⟨.polynomial 31, [7], ⟨145, false, (522747/1000000)⟩⟩, ⟨.polynomial 66, [9], ⟨135, false, (187209/250000)⟩⟩, ⟨.polynomial 66, [8], ⟨345, false, (192773/500000)⟩⟩]
def state71 : List Endpoint := [⟨345, false, (192773/500000)⟩, ⟨135, false, (187209/250000)⟩, ⟨145, false, (522747/1000000)⟩, ⟨134, false, (573047/1000000)⟩, ⟨234, false, (68529/125000)⟩, ⟨123, true, (347933/1000000)⟩, ⟨357, true, (201919/1000000)⟩, ⟨145, true, (426953/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 56, 63, 34, 29, 10, 31], ⟨146, true, (111327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 57, 64, 35, 19, 36, 31], ⟨467, true, (79713/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,4, true⟩, [49, 8, 61, 40, 68, 17, 50], ⟨47, false, (64981/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [50, 9, 62, 41, 50], ⟨237, false, (45807/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [51, 10, 63, 42, 18, 49], ⟨247, false, (376779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [52, 11, 64, 43, 9, 5], ⟨347, false, (397261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [53, 12, 65, 44, 11, 7], ⟨137, false, (362243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [54, 13, 66, 45, 26, 15, 58], ⟨179, true, (6627/40000)⟩⟩]
def state72 : List Endpoint := [⟨179, true, (6627/40000)⟩, ⟨137, false, (362243/1000000)⟩, ⟨347, false, (397261/1000000)⟩, ⟨247, false, (376779/1000000)⟩, ⟨237, false, (45807/100000)⟩, ⟨47, false, (64981/200000)⟩, ⟨467, true, (79713/500000)⟩, ⟨146, true, (111327/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨179, true, (6627/40000)⟩, ⟨137, false, (362243/1000000)⟩, ⟨347, false, (397261/1000000)⟩, ⟨247, false, (376779/1000000)⟩, ⟨237, false, (45807/100000)⟩, ⟨47, false, (64981/200000)⟩, ⟨467, true, (79713/500000)⟩, ⟨146, true, (111327/500000)⟩, ⟨345, false, (192773/500000)⟩, ⟨145, false, (522747/1000000)⟩, ⟨134, false, (573047/1000000)⟩, ⟨123, true, (347933/1000000)⟩, ⟨357, true, (201919/1000000)⟩, ⟨245, true, (287201/500000)⟩, ⟨234, true, (347933/1000000)⟩, ⟨34, true, (419097/1000000)⟩, ⟨278, true, (365591/1000000)⟩, ⟨157, true, (73401/500000)⟩, ⟨279, true, (83883/500000)⟩, ⟨136, true, (180947/1000000)⟩, ⟨46, true, (177411/1000000)⟩, ⟨789, true, (22481/125000)⟩, ⟨479, true, (35857/200000)⟩, ⟨137, true, (276491/1000000)⟩, ⟨37, true, (138571/500000)⟩, ⟨235, true, (167383/250000)⟩, ⟨289, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 20, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 45, 52, 53, 54, 55, 58, 60, 61, 62, 63, 65, 66, 67, 68, 70, 72, 73] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [26, 21, 18, 16, 13, 33, 32], ⟨457, true, (95889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [3, 7, 36, 37, 16, 25], ⟨36, true, (162991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [11, 19, 33, 1, 16, 27, 13], ⟨237, true, (405147/1000000)⟩⟩, ⟨.polynomial 79, [1, 23, 39], ⟨34, true, (216701/500000)⟩⟩, ⟨.polynomial 35, [1, 41, 16], ⟨235, true, (350033/500000)⟩⟩, ⟨.polynomial 87, [41, 24, 12], ⟨134, true, (496601/1000000)⟩⟩, ⟨.polynomial 39, [42, 41, 12], ⟨347, true, (172713/500000)⟩⟩, ⟨.polynomial 41, [30, 41, 7], ⟨139, true, (267583/500000)⟩⟩]
def state73 : List Endpoint := [⟨139, true, (267583/500000)⟩, ⟨347, true, (172713/500000)⟩, ⟨134, true, (496601/1000000)⟩, ⟨235, true, (350033/500000)⟩, ⟨34, true, (216701/500000)⟩, ⟨237, true, (405147/1000000)⟩, ⟨36, true, (162991/1000000)⟩, ⟨457, true, (95889/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 43, [39, 30, 8], ⟨149, true, (10949/25000)⟩⟩, ⟨.polynomial 107, [14, 19, 5, 40, 2], ⟨14, false, (211159/500000)⟩⟩, ⟨.polynomial 5, [51, 1, 50, 49, 0], ⟨129, true, (189907/1000000)⟩⟩, ⟨.polynomial 82, [14, 12, 8, 42, 4], ⟨127, false, (71511/250000)⟩⟩, ⟨.polynomial 8, [6, 49, 43, 7, 5, 50, 39], ⟨137, true, (143527/500000)⟩⟩, ⟨.polynomial 57, [24, 43, 5, 50, 2, 25, 41], ⟨157, true, (79997/500000)⟩⟩, ⟨.polynomial 106, [18, 2, 1], ⟨123, false, (22853/50000)⟩⟩, ⟨.polynomial 63, [27, 2, 1], ⟨135, true, (648967/1000000)⟩⟩]
def state74 : List Endpoint := [⟨135, true, (648967/1000000)⟩, ⟨123, false, (22853/50000)⟩, ⟨157, true, (79997/500000)⟩, ⟨137, true, (143527/500000)⟩, ⟨127, false, (71511/250000)⟩, ⟨129, true, (189907/1000000)⟩, ⟨14, false, (211159/500000)⟩, ⟨149, true, (10949/25000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨135, true, (648967/1000000)⟩, ⟨123, false, (22853/50000)⟩, ⟨347, true, (172713/500000)⟩, ⟨237, true, (405147/1000000)⟩, ⟨345, false, (192773/500000)⟩, ⟨235, false, (189/251)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 9, 13, 24, 45, 53] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 78, [2, 4], ⟨357, true, (107621/500000)⟩⟩, ⟨.polynomial 30, [2], ⟨234, false, (22853/50000)⟩⟩, ⟨.polynomial 66, [2], ⟨345, false, (351033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [8, 2, 9, 6, 1, 0], ⟨347, false, (171781/500000)⟩⟩]
def state75 : List Endpoint := [⟨347, false, (171781/500000)⟩, ⟨345, false, (351033/1000000)⟩, ⟨234, false, (22853/50000)⟩, ⟨357, true, (107621/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 6) (u := 0) (low := (172713/500000)) (high := (171781/500000))
    hstate75 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmpmm
