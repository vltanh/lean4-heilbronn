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

/-! The scalar contradiction of the CR/SH route Rpmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmppmm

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

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,4) true, Bracket.fact (3,7,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb10 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht10 (by rfl)
  let tb22 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: tb18
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht18 (by rfl)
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

def seeds : List Endpoint := [⟨169, false, (514555822101/759275000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((514555822101/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (1,[14, 127]), (-1,[17, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (1,[469, 28]), (-1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 0 4 1 7
def clause : Clause := [[(-1,[14, 279]), (-1,[147, 29]), (-1,[17, 249]), (1,[47, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 5 2 1 7 9
def clause : Clause := [[(-1,[127, 459]), (-1,[179, 245]), (-1,[279, 145]), (1,[129, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 8 0 2 7 9
def clause : Clause := [[(-1,[27, 589]), (-1,[279, 58]), (-1,[79, 258]), (1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 0 2 1 9
def clause : Clause := [[(-1,[12, 789]), (1,[129, 78]), (-1,[19, 278]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (1,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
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
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (-1,[25, 236]), (1,[26, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,2,7,8⟩
def clause : Clause := [[(-1,[12, 178]), (-1,[17, 128]), (1,[18, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,2,1,7,8⟩
def clause : Clause := [[(-1,[12, 78]), (1,[27, 18]), (-1,[28, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,0,3,6,9⟩
def clause : Clause := [[(-1,[23, 269]), (1,[26, 239]), (-1,[29, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (-1,[38, 279]), (1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(1,[129, 789]), (-1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(1,[247]), (-1,[279]), (-1,[249]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨4,5,1,6,8⟩
def clause : Clause := [[(-1,[145, 468]), (1,[456, 148]), (-1,[458, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(-1,[236, 467]), (-1,[246, 367]), (1,[267, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨4,0,5,6,8⟩
def clause : Clause := [[(-1,[45, 468]), (-1,[46, 458]), (1,[48, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (1,[129, 379]), (-1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨9,2,1,6,7⟩
def clause : Clause := [[(1,[129, 679]), (-1,[269, 179]), (-1,[279, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 8 3 4 1 7
def clause : Clause := [[(1,[134, 78]), (-1,[147, 38]), (-1,[137, 48]), (-1,[347, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (1,[157, 29]), (-1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (-1,[236, 137]), (1,[237, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,2,3,4,8⟩
def clause : Clause := [[(-1,[236, 468]), (-1,[246, 368]), (1,[268, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (1,[467, 28]), (-1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,6,9) true (by decide +kernel) (by decide +kernel),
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
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C101.terms (by
      have h := p.upper_area.2
      norm_num [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    signed_clause hs C127.terms (by simpa [C127.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 71, 49], ⟨26, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [18, 70, 48], ⟨27, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [10, 49, 23], ⟨127, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [62, 56, 61, 57, 14], ⟨126, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [49, 39, 46, 40, 10], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [96, 38, 79, 64, 2], ⟨14, true, (30879/250000)⟩⟩, ⟨.polynomial 6, [65, 83, 39, 98, 63, 85, 20], ⟨127, true, (33103/250000)⟩⟩, ⟨.polynomial 7, [64, 82, 54, 89, 62, 84, 26], ⟨479, true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (112813/1000000)⟩, ⟨127, true, (33103/250000)⟩, ⟨14, true, (30879/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨126, true, (11851/125000)⟩, ⟨127, false, (194791/500000)⟩, ⟨27, false, (194791/500000)⟩, ⟨26, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 83, 54, 85, 55, 84, 27], ⟨789, true, (112813/1000000)⟩⟩, ⟨.polynomial 9, [54, 86, 42, 95, 52, 88, 23], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 10, [74, 78, 49, 99, 71, 81, 25], ⟨269, true, (21037/200000)⟩⟩, ⟨.polynomial 11, [71, 82, 64, 91, 69, 87, 29], ⟨456, true, (21037/200000)⟩⟩, ⟨.polynomial 12, [70, 80, 1, 92, 67, 83, 30], ⟨469, true, (53577/500000)⟩⟩, ⟨.polynomial 13, [91, 69, 84, 73, 89, 71, 33], ⟨568, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [85, 69, 82, 72, 84, 70, 34], ⟨689, true, (112813/1000000)⟩⟩, ⟨.polynomial 15, [38, 82, 54, 74, 55, 73, 24], ⟨136, true, (104239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (104239/1000000)⟩, ⟨689, true, (112813/1000000)⟩, ⟨568, true, (112813/1000000)⟩, ⟨469, true, (53577/500000)⟩, ⟨456, true, (21037/200000)⟩, ⟨269, true, (21037/200000)⟩, ⟨137, true, (38003/250000)⟩, ⟨789, true, (112813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 63, 44, 73, 50, 9, 18], ⟨257, true, (111553/1000000)⟩⟩, ⟨.polynomial 17, [11, 64, 50, 105, 91, 72, 25], ⟨47, true, (27529/250000)⟩⟩, ⟨.polynomial 18, [54, 55, 46, 61, 52, 8, 20], ⟨357, true, (717/6250)⟩⟩, ⟨.polynomial 19, [12, 53, 40, 79, 66, 55, 27], ⟨457, true, (111553/1000000)⟩⟩, ⟨.polynomial 20, [112, 53, 3, 14, 97, 79, 23], ⟨27, true, (137593/1000000)⟩⟩, ⟨.polynomial 21, [107, 54, 2, 15, 98, 66, 24], ⟨37, true, (161769/1000000)⟩⟩, ⟨.polynomial 22, [48, 81, 69, 58, 73, 55, 24], ⟨257, true, (128681/1000000)⟩⟩, ⟨.polynomial 23, [2, 48, 70, 99, 92, 75, 40], ⟨578, true, (11239/100000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (11239/100000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨37, true, (161769/1000000)⟩, ⟨27, true, (137593/1000000)⟩, ⟨457, true, (111553/1000000)⟩, ⟨357, true, (717/6250)⟩, ⟨47, true, (27529/250000)⟩, ⟨257, true, (111553/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [118, 9, 86, 94, 113, 63, 39], ⟨269, true, (108387/1000000)⟩⟩, ⟨.polynomial 25, [116, 16, 97, 73, 113, 47, 33], ⟨78, true, (108387/1000000)⟩⟩, ⟨.polynomial 26, [5, 95, 73], ⟨29, true, (323593/1000000)⟩⟩, ⟨.polynomial 27, [5, 96, 64], ⟨39, true, (347769/1000000)⟩⟩, ⟨.polynomial 28, [10, 105, 8], ⟨45, true, (314669/1000000)⟩⟩, ⟨.polynomial 29, [11, 98, 21], ⟨49, true, (315929/1000000)⟩⟩, ⟨.polynomial 30, [4, 99, 21], ⟨89, true, (1571/5000)⟩⟩, ⟨.polynomial 31, [89, 84, 19], ⟨245, true, (58237/200000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (58237/200000)⟩, ⟨89, true, (1571/5000)⟩, ⟨49, true, (315929/1000000)⟩, ⟨45, true, (314669/1000000)⟩, ⟨39, true, (347769/1000000)⟩, ⟨29, true, (323593/1000000)⟩, ⟨78, true, (108387/1000000)⟩, ⟨269, true, (108387/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [90, 7, 19], ⟨249, true, (308541/1000000)⟩⟩, ⟨.polynomial 33, [86, 82, 19], ⟨258, true, (298813/1000000)⟩⟩, ⟨.polynomial 34, [30, 83, 58], ⟨128, true, (35101/125000)⟩⟩, ⟨.polynomial 35, [28, 82, 56], ⟨129, true, (79603/250000)⟩⟩, ⟨.polynomial 36, [85, 11, 21], ⟨289, true, (1571/5000)⟩⟩, ⟨.polynomial 37, [81, 76, 24], ⟨349, true, (146577/500000)⟩⟩, ⟨.polynomial 38, [18, 71, 67], ⟨145, true, (297553/1000000)⟩⟩, ⟨.polynomial 39, [72, 31, 60], ⟨149, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (298813/1000000)⟩, ⟨145, true, (297553/1000000)⟩, ⟨349, true, (146577/500000)⟩, ⟨289, true, (1571/5000)⟩, ⟨129, true, (79603/250000)⟩, ⟨128, true, (35101/125000)⟩, ⟨258, true, (298813/1000000)⟩, ⟨249, true, (308541/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [69, 16, 62], ⟨158, true, (29839/100000)⟩⟩, ⟨.polynomial 41, [63, 62, 32], ⟨189, true, (298813/1000000)⟩⟩, ⟨.polynomial 42, [112, 59], ⟨269, true, (122023/1000000)⟩⟩, ⟨.polynomial 43, [7, 43], ⟨126, true, (107477/1000000)⟩⟩, ⟨.polynomial 44, [5], ⟨134, false, (702447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [65, 103, 126, 135, 64, 59], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 104, 127, 136, 129, 108, 88], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [66, 24, 124, 26, 67, 58], ⟨247, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨126, true, (107477/1000000)⟩, ⟨269, true, (122023/1000000)⟩, ⟨189, true, (298813/1000000)⟩, ⟨158, true, (29839/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨126, true, (107477/1000000)⟩, ⟨269, true, (122023/1000000)⟩, ⟨189, true, (298813/1000000)⟩, ⟨158, true, (29839/100000)⟩, ⟨149, true, (298813/1000000)⟩, ⟨145, true, (297553/1000000)⟩, ⟨349, true, (146577/500000)⟩, ⟨289, true, (1571/5000)⟩, ⟨129, true, (79603/250000)⟩, ⟨128, true, (35101/125000)⟩, ⟨258, true, (298813/1000000)⟩, ⟨249, true, (308541/1000000)⟩, ⟨245, true, (58237/200000)⟩, ⟨89, true, (1571/5000)⟩, ⟨49, true, (315929/1000000)⟩, ⟨45, true, (314669/1000000)⟩, ⟨39, true, (347769/1000000)⟩, ⟨29, true, (323593/1000000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨37, true, (161769/1000000)⟩, ⟨27, true, (137593/1000000)⟩, ⟨47, true, (27529/250000)⟩, ⟨136, true, (104239/1000000)⟩, ⟨689, true, (112813/1000000)⟩, ⟨568, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨479, true, (112813/1000000)⟩, ⟨127, true, (33103/250000)⟩, ⟨14, true, (30879/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨27, false, (194791/500000)⟩, ⟨26, false, (194791/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 30, 32, 33, 34, 38, 40, 41, 42, 43, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 101, 104, 106, 107, 110, 111, 112, 113, 114, 115, 117, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 137, 138, 139, 141, 142] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [53, 22, 96, 24, 92, 12, 60], ⟨179, true, (123381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 79, 92, 108, 20, 17, 68], ⟨456, true, (80419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [53, 78, 92, 26, 106, 90, 73], ⟨357, true, (146549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [54, 79, 93, 27, 100, 83, 62], ⟨567, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [54, 1, 100, 27, 53, 44], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 6, 96, 107, 37, 80, 38], ⟨146, true, (165889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 7, 97, 108, 31, 79, 69], ⟨467, true, (31641/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [56, 8, 98, 109, 25, 17, 69], ⟨469, true, (171069/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (171069/1000000)⟩, ⟨467, true, (31641/250000)⟩, ⟨146, true, (165889/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨567, true, (123053/1000000)⟩, ⟨357, true, (146549/1000000)⟩, ⟨456, true, (80419/500000)⟩, ⟨179, true, (123381/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 9, 99, 110, 102, 37, 63], ⟨167, true, (51267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [54, 7, 89, 91, 85, 39, 67], ⟨679, true, (9567/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 4, 14, 92, 53, 47], ⟨169, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [11, 4, 90, 93, 119, 43, 105], ⟨16, true, (97753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [12, 5, 91, 94, 96, 84, 81], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [56, 12, 89, 44, 56], ⟨127, false, (359201/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [57, 13, 90, 45, 100, 40, 84], ⟨367, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [58, 14, 91, 46, 31, 24, 81], ⟨457, true, (168533/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (168533/1000000)⟩, ⟨367, true, (18963/200000)⟩, ⟨127, false, (359201/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨16, true, (97753/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨679, true, (9567/100000)⟩, ⟨167, true, (51267/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [59, 15, 92, 47, 31, 24], ⟨479, true, (114419/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [60, 16, 93, 48, 31, 24, 74], ⟨578, true, (170303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [61, 17, 94, 49, 29, 24], ⟨789, true, (7227/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [58, 46, 89, 6, 129, 125, 40], ⟨26, true, (9927/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [59, 47, 90, 7, 121, 40], ⟨36, true, (2477/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [60, 48, 91, 8, 108, 34, 33], ⟨126, true, (1977/12500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [61, 49, 92, 9, 107, 99, 98], ⟨267, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 84, 88, 7, 128, 127, 126], ⟨37, true, (88301/500000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (88301/500000)⟩, ⟨267, true, (118069/1000000)⟩, ⟨126, true, (1977/12500)⟩, ⟨36, true, (2477/25000)⟩, ⟨26, true, (9927/62500)⟩, ⟨789, true, (7227/62500)⟩, ⟨578, true, (170303/1000000)⟩, ⟨479, true, (114419/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (88301/500000)⟩, ⟨267, true, (118069/1000000)⟩, ⟨126, true, (1977/12500)⟩, ⟨36, true, (2477/25000)⟩, ⟨26, true, (9927/62500)⟩, ⟨789, true, (7227/62500)⟩, ⟨578, true, (170303/1000000)⟩, ⟨479, true, (114419/1000000)⟩, ⟨457, true, (168533/1000000)⟩, ⟨367, true, (18963/200000)⟩, ⟨127, false, (359201/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨16, true, (97753/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨679, true, (9567/100000)⟩, ⟨167, true, (51267/500000)⟩, ⟨469, true, (171069/1000000)⟩, ⟨467, true, (31641/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨567, true, (123053/1000000)⟩, ⟨456, true, (80419/500000)⟩, ⟨179, true, (123381/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨269, true, (122023/1000000)⟩, ⟨129, true, (79603/250000)⟩, ⟨258, true, (298813/1000000)⟩, ⟨89, true, (1571/5000)⟩, ⟨29, true, (323593/1000000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨47, true, (27529/250000)⟩, ⟨568, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨27, false, (194791/500000)⟩, ⟨26, false, (194791/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 29, 36, 38, 41, 45, 46, 49, 52, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 96, 98, 99, 100, 102, 104, 105, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128, 132, 133, 134] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 58, 61, 8, 89, 86, 12], ⟨67, true, (31111/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 59, 62, 9, 61, 33, 55], ⟨678, true, (96201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [39, 23, 9, 63, 95, 94, 31], ⟨27, true, (10633/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [40, 24, 10, 64, 91, 85, 31], ⟨78, true, (6437/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [41, 25, 11, 65, 78, 30], ⟨127, true, (5697/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [42, 26, 12, 66, 42], ⟨479, false, (359201/1000000)⟩⟩, ⟨.polynomial 45, [3, 91, 36], ⟨25, true, (391809/1000000)⟩⟩, ⟨.polynomial 0, [11, 87, 77], ⟨28, true, (5388/15625)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (5388/15625)⟩, ⟨25, true, (391809/1000000)⟩, ⟨479, false, (359201/1000000)⟩, ⟨127, true, (5697/40000)⟩, ⟨78, true, (6437/50000)⟩, ⟨27, true, (10633/62500)⟩, ⟨678, true, (96201/1000000)⟩, ⟨67, true, (31111/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [5, 87, 77], ⟨29, true, (11129/31250)⟩⟩, ⟨.polynomial 46, [12, 89, 20], ⟨38, true, (157027/500000)⟩⟩, ⟨.polynomial 47, [10, 89, 74], ⟨39, true, (181301/500000)⟩⟩, ⟨.polynomial 48, [42, 96, 19], ⟨45, true, (371649/1000000)⟩⟩, ⟨.polynomial 49, [43, 91, 19], ⟨49, true, (63507/200000)⟩⟩, ⟨.polynomial 50, [98, 12, 32], ⟨56, true, (340497/1000000)⟩⟩, ⟨.polynomial 51, [99, 10, 20], ⟨58, true, (392043/1000000)⟩⟩, ⟨.polynomial 52, [14, 94, 29], ⟨69, true, (156557/500000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (156557/500000)⟩, ⟨58, true, (392043/1000000)⟩, ⟨56, true, (340497/1000000)⟩, ⟨49, true, (63507/200000)⟩, ⟨45, true, (371649/1000000)⟩, ⟨39, true, (181301/500000)⟩, ⟨38, true, (157027/500000)⟩, ⟨29, true, (11129/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [12, 95, 21], ⟨89, true, (84343/250000)⟩⟩, ⟨.polynomial 54, [90, 88, 37], ⟨245, true, (173419/500000)⟩⟩, ⟨.polynomial 55, [91, 19, 35], ⟨247, true, (337633/1000000)⟩⟩, ⟨.polynomial 56, [92, 44, 35], ⟨249, true, (96523/250000)⟩⟩, ⟨.polynomial 57, [22, 90, 74], ⟨128, true, (2151/6250)⟩⟩, ⟨.polynomial 2, [16, 90, 42], ⟨129, true, (179403/500000)⟩⟩, ⟨.polynomial 58, [23, 92, 20], ⟨278, true, (30727/100000)⟩⟩, ⟨.polynomial 59, [90, 32, 40], ⟨347, true, (314379/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (314379/1000000)⟩, ⟨278, true, (30727/100000)⟩, ⟨129, true, (179403/500000)⟩, ⟨128, true, (2151/6250)⟩, ⟨249, true, (96523/250000)⟩, ⟨247, true, (337633/1000000)⟩, ⟨245, true, (173419/500000)⟩, ⟨89, true, (84343/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [91, 89, 40], ⟨349, true, (357069/1000000)⟩⟩, ⟨.polynomial 61, [58, 89, 46], ⟨139, true, (368393/1000000)⟩⟩, ⟨.polynomial 62, [35, 37, 24], ⟨378, true, (31299/100000)⟩⟩, ⟨.polynomial 63, [35, 88, 85], ⟨145, true, (354533/1000000)⟩⟩, ⟨.polynomial 64, [89, 35, 49], ⟨149, true, (827/2500)⟩⟩, ⟨.polynomial 65, [44, 50, 43], ⟨169, true, (64317/200000)⟩⟩, ⟨.polynomial 66, [124, 101, 23, 106, 65], ⟨235, true, (28933/250000)⟩⟩, ⟨.polynomial 4, [99, 94, 97, 3, 72], ⟨148, true, (125859/1000000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (125859/1000000)⟩, ⟨235, true, (28933/250000)⟩, ⟨169, true, (64317/200000)⟩, ⟨149, true, (827/2500)⟩, ⟨145, true, (354533/1000000)⟩, ⟨378, true, (31299/100000)⟩, ⟨139, true, (368393/1000000)⟩, ⟨349, true, (357069/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [124, 93, 115, 106, 42], ⟨14, true, (133963/1000000)⟩⟩, ⟨.polynomial 67, [125, 86, 116, 12, 43], ⟨18, true, (3537/31250)⟩⟩, ⟨.polynomial 68, [24, 97, 19, 100, 74], ⟨48, true, (14261/125000)⟩⟩, ⟨.polynomial 69, [15, 91, 104, 97, 29], ⟨259, true, (3101/25000)⟩⟩, ⟨.polynomial 70, [11, 93, 10, 98, 73], ⟨359, true, (3663/31250)⟩⟩, ⟨.polynomial 6, [111, 122, 98, 30, 18, 124, 84], ⟨127, true, (486/3125)⟩⟩, ⟨.polynomial 7, [19, 122, 107, 26, 18, 123, 89], ⟨479, true, (147637/1000000)⟩⟩, ⟨.polynomial 9, [107, 124, 100, 130, 15, 126, 86], ⟨137, true, (156781/1000000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (156781/1000000)⟩, ⟨479, true, (147637/1000000)⟩, ⟨127, true, (486/3125)⟩, ⟨359, true, (3663/31250)⟩, ⟨259, true, (3101/25000)⟩, ⟨48, true, (14261/125000)⟩, ⟨18, true, (3537/31250)⟩, ⟨14, true, (133963/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨137, true, (156781/1000000)⟩, ⟨479, true, (147637/1000000)⟩, ⟨127, true, (486/3125)⟩, ⟨359, true, (3663/31250)⟩, ⟨259, true, (3101/25000)⟩, ⟨48, true, (14261/125000)⟩, ⟨18, true, (3537/31250)⟩, ⟨14, true, (133963/1000000)⟩, ⟨148, true, (125859/1000000)⟩, ⟨235, true, (28933/250000)⟩, ⟨169, true, (64317/200000)⟩, ⟨149, true, (827/2500)⟩, ⟨145, true, (354533/1000000)⟩, ⟨378, true, (31299/100000)⟩, ⟨139, true, (368393/1000000)⟩, ⟨349, true, (357069/1000000)⟩, ⟨278, true, (30727/100000)⟩, ⟨129, true, (179403/500000)⟩, ⟨249, true, (96523/250000)⟩, ⟨247, true, (337633/1000000)⟩, ⟨245, true, (173419/500000)⟩, ⟨89, true, (84343/250000)⟩, ⟨69, true, (156557/500000)⟩, ⟨58, true, (392043/1000000)⟩, ⟨56, true, (340497/1000000)⟩, ⟨49, true, (63507/200000)⟩, ⟨45, true, (371649/1000000)⟩, ⟨39, true, (181301/500000)⟩, ⟨38, true, (157027/500000)⟩, ⟨29, true, (11129/31250)⟩, ⟨28, true, (5388/15625)⟩, ⟨25, true, (391809/1000000)⟩, ⟨27, true, (10633/62500)⟩, ⟨67, true, (31111/250000)⟩, ⟨37, true, (88301/500000)⟩, ⟨267, true, (118069/1000000)⟩, ⟨26, true, (9927/62500)⟩, ⟨578, true, (170303/1000000)⟩, ⟨457, true, (168533/1000000)⟩, ⟨127, false, (359201/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨469, true, (171069/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨179, true, (123381/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨258, true, (298813/1000000)⟩, ⟨27, false, (194791/500000)⟩, ⟨26, false, (194791/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 39, 40, 41, 44, 46, 48, 50, 51, 53, 56, 58, 61, 62, 63, 64, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 130, 131, 132, 134] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [7, 82, 74, 29, 95, 18, 58], ⟨47, true, (141569/1000000)⟩⟩, ⟨.polynomial 71, [31, 79, 22, 90, 30, 41, 58], ⟨36, true, (15243/125000)⟩⟩, ⟨.polynomial 72, [75, 29, 95, 17, 7, 80, 56], ⟨46, true, (14047/125000)⟩⟩, ⟨.polynomial 73, [37, 11, 16, 10, 31, 77, 50], ⟨78, true, (132911/1000000)⟩⟩, ⟨.polynomial 22, [74, 91, 86, 16, 8, 78, 56], ⟨257, true, (145901/1000000)⟩⟩, ⟨.polynomial 74, [106, 75, 22, 102, 99, 0, 69], ⟨157, true, (48287/500000)⟩⟩, ⟨.polynomial 75, [26, 99, 32, 89, 37, 79, 73], ⟨568, true, (9353/62500)⟩⟩, ⟨.polynomial 76, [25, 100, 32, 90, 36, 80, 74], ⟨689, true, (35709/250000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (35709/250000)⟩, ⟨568, true, (9353/62500)⟩, ⟨157, true, (48287/500000)⟩, ⟨257, true, (145901/1000000)⟩, ⟨78, true, (132911/1000000)⟩, ⟨46, true, (14047/125000)⟩, ⟨36, true, (15243/125000)⟩, ⟨47, true, (141569/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [109, 0, 25, 101, 102, 91, 72], ⟨168, true, (96079/1000000)⟩⟩, ⟨.polynomial 78, [20, 49, 23, 82, 24, 0, 56], ⟨689, true, (38763/250000)⟩⟩, ⟨.polynomial 24, [112, 0, 98, 32, 40, 88, 73], ⟨269, true, (821/6250)⟩⟩, ⟨.polynomial 79, [59, 103, 34, 93, 41, 81, 77], ⟨789, true, (17449/125000)⟩⟩, ⟨.polynomial 80, [48, 9, 98], ⟨24, true, (22763/62500)⟩⟩, ⟨.polynomial 81, [11, 10, 93], ⟨34, true, (8183/25000)⟩⟩, ⟨.polynomial 82, [12, 107, 54], ⟨38, true, (168459/500000)⟩⟩, ⟨.polynomial 28, [14, 112, 53], ⟨45, true, (201551/500000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (201551/500000)⟩, ⟨38, true, (168459/500000)⟩, ⟨34, true, (8183/25000)⟩, ⟨24, true, (22763/62500)⟩, ⟨789, true, (17449/125000)⟩, ⟨269, true, (821/6250)⟩, ⟨689, true, (38763/250000)⟩, ⟨168, true, (96079/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [15, 108, 17], ⟨49, true, (191103/500000)⟩⟩, ⟨.polynomial 83, [114, 13, 54], ⟨58, true, (198107/500000)⟩⟩, ⟨.polynomial 84, [63, 57, 92], ⟨124, false, (863201/1000000)⟩⟩, ⟨.polynomial 32, [105, 8, 61], ⟨249, true, (395429/1000000)⟩⟩, ⟨.polynomial 33, [104, 103, 13], ⟨258, true, (10489/31250)⟩⟩, ⟨.polynomial 35, [23, 103, 65], ⟨129, true, (371901/1000000)⟩⟩, ⟨.polynomial 36, [105, 11, 12], ⟨289, true, (94853/250000)⟩⟩, ⟨.polynomial 38, [61, 97, 17], ⟨145, true, (358107/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (358107/1000000)⟩, ⟨289, true, (94853/250000)⟩, ⟨129, true, (371901/1000000)⟩, ⟨258, true, (10489/31250)⟩, ⟨249, true, (395429/1000000)⟩, ⟨124, false, (863201/1000000)⟩, ⟨58, true, (198107/500000)⟩, ⟨49, true, (191103/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [98, 25, 68], ⟨149, true, (182009/500000)⟩⟩, ⟨.polynomial 40, [19, 62, 93], ⟨158, true, (359877/1000000)⟩⟩, ⟨.polynomial 41, [94, 70, 14], ⟨189, true, (355973/1000000)⟩⟩, ⟨.polynomial 43, [5, 68], ⟨126, true, (23107/125000)⟩⟩, ⟨.polynomial 85, [38, 86], ⟨269, true, (17581/125000)⟩⟩, ⟨.polynomial 44, [5], ⟨134, false, (641893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [97, 116, 27, 66, 15, 118, 109], ⟨368, true, (1007/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [98, 117, 28, 67, 127, 35, 106], ⟨569, true, (19611/200000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (19611/200000)⟩, ⟨368, true, (1007/8000)⟩, ⟨134, false, (641893/1000000)⟩, ⟨269, true, (17581/125000)⟩, ⟨126, true, (23107/125000)⟩, ⟨189, true, (355973/1000000)⟩, ⟨158, true, (359877/1000000)⟩, ⟨149, true, (182009/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [98, 27, 129, 64, 37, 117, 108], ⟨478, true, (97459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [99, 28, 130, 65, 127, 11, 104], ⟨179, true, (130591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [99, 117, 127, 70, 18, 54, 110], ⟨456, true, (92059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [100, 118, 128, 71, 34, 54, 2], ⟨467, true, (4481/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [100, 118, 128, 68, 136, 45, 39], ⟨357, true, (83023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [101, 119, 129, 69, 35, 126, 115], ⟨367, true, (24419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [102, 120, 130, 70, 22, 58, 113], ⟨457, true, (92059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [103, 121, 131, 71, 63, 123, 7], ⟨567, true, (134483/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (134483/1000000)⟩, ⟨457, true, (92059/500000)⟩, ⟨367, true, (24419/250000)⟩, ⟨357, true, (83023/500000)⟩, ⟨467, true, (4481/31250)⟩, ⟨456, true, (92059/500000)⟩, ⟨179, true, (130591/1000000)⟩, ⟨478, true, (97459/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨567, true, (134483/1000000)⟩, ⟨457, true, (92059/500000)⟩, ⟨367, true, (24419/250000)⟩, ⟨357, true, (83023/500000)⟩, ⟨467, true, (4481/31250)⟩, ⟨456, true, (92059/500000)⟩, ⟨179, true, (130591/1000000)⟩, ⟨368, true, (1007/8000)⟩, ⟨134, false, (641893/1000000)⟩, ⟨269, true, (17581/125000)⟩, ⟨126, true, (23107/125000)⟩, ⟨189, true, (355973/1000000)⟩, ⟨158, true, (359877/1000000)⟩, ⟨149, true, (182009/500000)⟩, ⟨145, true, (358107/1000000)⟩, ⟨289, true, (94853/250000)⟩, ⟨129, true, (371901/1000000)⟩, ⟨258, true, (10489/31250)⟩, ⟨249, true, (395429/1000000)⟩, ⟨124, false, (863201/1000000)⟩, ⟨58, true, (198107/500000)⟩, ⟨49, true, (191103/500000)⟩, ⟨34, true, (8183/25000)⟩, ⟨24, true, (22763/62500)⟩, ⟨689, true, (38763/250000)⟩, ⟨568, true, (9353/62500)⟩, ⟨157, true, (48287/500000)⟩, ⟨257, true, (145901/1000000)⟩, ⟨46, true, (14047/125000)⟩, ⟨36, true, (15243/125000)⟩, ⟨47, true, (141569/1000000)⟩, ⟨137, true, (156781/1000000)⟩, ⟨479, true, (147637/1000000)⟩, ⟨127, true, (486/3125)⟩, ⟨48, true, (14261/125000)⟩, ⟨18, true, (3537/31250)⟩, ⟨14, true, (133963/1000000)⟩, ⟨148, true, (125859/1000000)⟩, ⟨235, true, (28933/250000)⟩, ⟨378, true, (31299/100000)⟩, ⟨349, true, (357069/1000000)⟩, ⟨278, true, (30727/100000)⟩, ⟨245, true, (173419/500000)⟩, ⟨56, true, (340497/1000000)⟩, ⟨39, true, (181301/500000)⟩, ⟨29, true, (11129/31250)⟩, ⟨28, true, (5388/15625)⟩, ⟨67, true, (31111/250000)⟩, ⟨267, true, (118069/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨27, false, (194791/500000)⟩, ⟨26, false, (194791/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 30, 33, 34, 35, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 53, 55, 56, 60, 64, 67, 69, 70, 73, 75, 83, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 7, 96, 29, 36, 84, 37], ⟨146, true, (175871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [67, 8, 97, 30, 22, 41, 76], ⟨469, true, (99457/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 9, 98, 31, 100, 33, 73], ⟨167, true, (20661/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [68, 4, 103, 33, 99, 79, 28], ⟨678, true, (52311/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [55, 4, 51, 104, 108, 42, 96], ⟨237, true, (48869/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [67, 10, 92, 94, 90, 37, 78], ⟨679, true, (25091/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [25, 5, 16, 95, 67, 61], ⟨169, false, (51357/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [57, 11, 55, 96, 110, 43, 105], ⟨16, true, (101101/1000000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (101101/1000000)⟩, ⟨169, false, (51357/100000)⟩, ⟨679, true, (25091/250000)⟩, ⟨237, true, (48869/500000)⟩, ⟨678, true, (52311/500000)⟩, ⟨167, true, (20661/200000)⟩, ⟨469, true, (99457/500000)⟩, ⟨146, true, (175871/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [58, 12, 56, 97, 99, 90, 47], ⟨368, true, (127269/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [70, 15, 94, 42, 70], ⟨127, false, (351991/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [71, 16, 95, 43, 52, 24, 88], ⟨457, true, (96713/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [72, 17, 96, 44, 29, 24], ⟨479, true, (148533/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [73, 18, 97, 45, 29, 24, 84], ⟨578, true, (95587/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [74, 19, 98, 46, 28, 24], ⟨789, true, (143599/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [71, 38, 95, 5, 118, 60, 59], ⟨26, true, (7019/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [72, 39, 96, 6, 10, 56, 100], ⟨267, true, (1921/15625)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (1921/15625)⟩, ⟨26, true, (7019/40000)⟩, ⟨789, true, (143599/1000000)⟩, ⟨578, true, (95587/500000)⟩, ⟨479, true, (148533/1000000)⟩, ⟨457, true, (96713/500000)⟩, ⟨127, false, (351991/1000000)⟩, ⟨368, true, (127269/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 42, 93, 5, 44, 59, 8], ⟨67, true, (141673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [73, 43, 94, 6, 51, 37, 52], ⟨78, true, (79533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [74, 44, 95, 7, 77, 26], ⟨347, false, (523479/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [74, 25, 7, 96, 42, 122, 64], ⟨27, true, (24631/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [75, 26, 8, 97, 42, 122, 64], ⟨37, true, (47431/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [76, 27, 9, 98, 111, 37], ⟨127, true, (4887/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [77, 28, 10, 99, 77], ⟨479, false, (351991/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [16, 17, 29, 20, 60, 99, 98], ⟨478, true, (99421/1000000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (99421/1000000)⟩, ⟨479, false, (351991/1000000)⟩, ⟨127, true, (4887/31250)⟩, ⟨37, true, (47431/250000)⟩, ⟨27, true, (24631/125000)⟩, ⟨347, false, (523479/1000000)⟩, ⟨78, true, (79533/500000)⟩, ⟨67, true, (141673/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨478, true, (99421/1000000)⟩, ⟨479, false, (351991/1000000)⟩, ⟨127, true, (4887/31250)⟩, ⟨37, true, (47431/250000)⟩, ⟨27, true, (24631/125000)⟩, ⟨347, false, (523479/1000000)⟩, ⟨78, true, (79533/500000)⟩, ⟨67, true, (141673/1000000)⟩, ⟨267, true, (1921/15625)⟩, ⟨26, true, (7019/40000)⟩, ⟨789, true, (143599/1000000)⟩, ⟨578, true, (95587/500000)⟩, ⟨479, true, (148533/1000000)⟩, ⟨457, true, (96713/500000)⟩, ⟨127, false, (351991/1000000)⟩, ⟨368, true, (127269/1000000)⟩, ⟨169, false, (51357/100000)⟩, ⟨678, true, (52311/500000)⟩, ⟨469, true, (99457/500000)⟩, ⟨146, true, (175871/1000000)⟩, ⟨567, true, (134483/1000000)⟩, ⟨367, true, (24419/250000)⟩, ⟨357, true, (83023/500000)⟩, ⟨467, true, (4481/31250)⟩, ⟨456, true, (92059/500000)⟩, ⟨179, true, (130591/1000000)⟩, ⟨134, false, (641893/1000000)⟩, ⟨269, true, (17581/125000)⟩, ⟨126, true, (23107/125000)⟩, ⟨258, true, (10489/31250)⟩, ⟨689, true, (38763/250000)⟩, ⟨157, true, (48287/500000)⟩, ⟨257, true, (145901/1000000)⟩, ⟨36, true, (15243/125000)⟩, ⟨47, true, (141569/1000000)⟩, ⟨137, true, (156781/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨27, false, (194791/500000)⟩, ⟨26, false, (194791/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 41, 48, 50, 51, 53, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [4, 86, 32], ⟨25, true, (435949/1000000)⟩⟩, ⟨.polynomial 0, [10, 83, 74], ⟨28, true, (14459/40000)⟩⟩, ⟨.polynomial 1, [6, 83, 74], ⟨29, true, (47881/125000)⟩⟩, ⟨.polynomial 86, [6, 89, 25], ⟨35, true, (44877/100000)⟩⟩, ⟨.polynomial 46, [37, 86, 19], ⟨38, true, (342213/1000000)⟩⟩, ⟨.polynomial 47, [8, 86, 72], ⟨39, true, (93931/250000)⟩⟩, ⟨.polynomial 48, [40, 92, 19], ⟨45, true, (85599/200000)⟩⟩, ⟨.polynomial 49, [41, 88, 19], ⟨49, true, (191551/500000)⟩⟩]
def state22 : List Endpoint := [⟨49, true, (191551/500000)⟩, ⟨45, true, (85599/200000)⟩, ⟨39, true, (93931/250000)⟩, ⟨38, true, (342213/1000000)⟩, ⟨35, true, (44877/100000)⟩, ⟨29, true, (47881/125000)⟩, ⟨28, true, (14459/40000)⟩, ⟨25, true, (435949/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [94, 15, 28], ⟨56, true, (92289/250000)⟩⟩, ⟨.polynomial 51, [95, 15, 20], ⟨58, true, (11081/25000)⟩⟩, ⟨.polynomial 53, [16, 91, 20], ⟨89, true, (79133/200000)⟩⟩, ⟨.polynomial 54, [87, 85, 35], ⟨245, true, (185059/500000)⟩⟩, ⟨.polynomial 87, [88, 40, 31], ⟨124, true, (453727/1000000)⟩⟩, ⟨.polynomial 55, [89, 21, 36], ⟨247, true, (44917/125000)⟩⟩, ⟨.polynomial 56, [90, 41, 32], ⟨249, true, (216281/500000)⟩⟩, ⟨.polynomial 2, [17, 87, 40], ⟨129, true, (15199/40000)⟩⟩]
def state23 : List Endpoint := [⟨129, true, (15199/40000)⟩, ⟨249, true, (216281/500000)⟩, ⟨247, true, (44917/125000)⟩, ⟨124, true, (453727/1000000)⟩, ⟨245, true, (185059/500000)⟩, ⟨89, true, (79133/200000)⟩, ⟨58, true, (11081/25000)⟩, ⟨56, true, (92289/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [24, 89, 33], ⟨278, true, (160283/500000)⟩⟩, ⟨.polynomial 88, [90, 44, 47], ⟨289, true, (3887/10000)⟩⟩, ⟨.polynomial 59, [88, 39, 41], ⟨347, true, (83517/250000)⟩⟩, ⟨.polynomial 60, [89, 87, 37], ⟨349, true, (192457/500000)⟩⟩, ⟨.polynomial 61, [55, 87, 45], ⟨139, true, (95093/250000)⟩⟩, ⟨.polynomial 62, [42, 36, 38], ⟨378, true, (329567/1000000)⟩⟩, ⟨.polynomial 63, [35, 86, 53], ⟨145, true, (383/1000)⟩⟩, ⟨.polynomial 64, [87, 35, 48], ⟨149, true, (93031/250000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (93031/250000)⟩, ⟨145, true, (383/1000)⟩, ⟨378, true, (329567/1000000)⟩, ⟨139, true, (95093/250000)⟩, ⟨349, true, (192457/500000)⟩, ⟨347, true, (83517/250000)⟩, ⟨289, true, (3887/10000)⟩, ⟨278, true, (160283/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 89, [113, 30, 22, 108, 63], ⟨18, true, (62131/500000)⟩⟩, ⟨.polynomial 66, [115, 99, 24, 103, 65], ⟨235, true, (126269/1000000)⟩⟩, ⟨.polynomial 90, [116, 53, 23, 104, 66], ⟨239, true, (25003/200000)⟩⟩, ⟨.polynomial 4, [98, 93, 96, 4, 73], ⟨148, true, (130459/1000000)⟩⟩, ⟨.polynomial 5, [117, 92, 112, 15, 42], ⟨14, true, (144451/1000000)⟩⟩, ⟨.polynomial 91, [33, 93, 113, 15, 43], ⟨47, true, (73501/500000)⟩⟩, ⟨.polynomial 68, [25, 96, 20, 99, 75], ⟨48, true, (12691/100000)⟩⟩, ⟨.polynomial 69, [16, 91, 103, 96, 32], ⟨259, true, (138859/1000000)⟩⟩]
def state25 : List Endpoint := [⟨259, true, (138859/1000000)⟩, ⟨48, true, (12691/100000)⟩, ⟨47, true, (73501/500000)⟩, ⟨14, true, (144451/1000000)⟩, ⟨148, true, (130459/1000000)⟩, ⟨239, true, (25003/200000)⟩, ⟨235, true, (126269/1000000)⟩, ⟨18, true, (62131/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 92, [12, 92, 99, 97, 33], ⟨359, true, (12627/100000)⟩⟩, ⟨.polynomial 6, [20, 119, 97, 32, 19, 120, 85], ⟨127, true, (33669/200000)⟩⟩, ⟨.polynomial 7, [20, 119, 106, 27, 19, 120, 90], ⟨479, true, (8221/50000)⟩⟩, ⟨.polynomial 8, [18, 120, 17, 121, 107, 25, 91], ⟨789, true, (155337/1000000)⟩⟩, ⟨.polynomial 9, [107, 122, 100, 32, 17, 123, 88], ⟨137, true, (162717/1000000)⟩⟩, ⟨.polynomial 93, [98, 7, 13, 123, 102, 121, 80], ⟨79, true, (12363/125000)⟩⟩, ⟨.polynomial 94, [38, 116, 16, 114, 107, 46, 43], ⟨268, true, (49027/500000)⟩⟩, ⟨.polynomial 17, [10, 111, 103, 36, 123, 24, 87], ⟨47, true, (77561/500000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (77561/500000)⟩, ⟨268, true, (49027/500000)⟩, ⟨79, true, (12363/125000)⟩, ⟨137, true, (162717/1000000)⟩, ⟨789, true, (155337/1000000)⟩, ⟨479, true, (8221/50000)⟩, ⟨127, true, (33669/200000)⟩, ⟨359, true, (12627/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [38, 108, 29, 118, 37, 55, 87], ⟨36, true, (27191/200000)⟩⟩, ⟨.polynomial 72, [104, 35, 123, 21, 10, 109, 85], ⟨46, true, (59813/500000)⟩⟩, ⟨.polynomial 73, [45, 14, 20, 13, 37, 106, 68], ⟨78, true, (81153/500000)⟩⟩, ⟨.polynomial 95, [121, 19, 111, 30, 16, 62, 69], ⟨269, true, (30781/200000)⟩⟩, ⟨.polynomial 22, [104, 31, 116, 21, 12, 108, 86], ⟨257, true, (15763/100000)⟩⟩, ⟨.polynomial 74, [134, 105, 29, 131, 128, 0, 99], ⟨157, true, (10189/100000)⟩⟩, ⟨.polynomial 75, [34, 128, 39, 7, 45, 109, 103], ⟨568, true, (33893/200000)⟩⟩, ⟨.polynomial 76, [32, 129, 39, 8, 44, 110, 104], ⟨689, true, (164371/1000000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (164371/1000000)⟩, ⟨568, true, (33893/200000)⟩, ⟨157, true, (10189/100000)⟩, ⟨257, true, (15763/100000)⟩, ⟨269, true, (30781/200000)⟩, ⟨78, true, (81153/500000)⟩, ⟨46, true, (59813/500000)⟩, ⟨36, true, (27191/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨689, true, (164371/1000000)⟩, ⟨568, true, (33893/200000)⟩, ⟨157, true, (10189/100000)⟩, ⟨257, true, (15763/100000)⟩, ⟨269, true, (30781/200000)⟩, ⟨78, true, (81153/500000)⟩, ⟨46, true, (59813/500000)⟩, ⟨36, true, (27191/200000)⟩, ⟨47, true, (77561/500000)⟩, ⟨268, true, (49027/500000)⟩, ⟨79, true, (12363/125000)⟩, ⟨137, true, (162717/1000000)⟩, ⟨789, true, (155337/1000000)⟩, ⟨479, true, (8221/50000)⟩, ⟨127, true, (33669/200000)⟩, ⟨359, true, (12627/100000)⟩, ⟨259, true, (138859/1000000)⟩, ⟨48, true, (12691/100000)⟩, ⟨14, true, (144451/1000000)⟩, ⟨148, true, (130459/1000000)⟩, ⟨235, true, (126269/1000000)⟩, ⟨18, true, (62131/500000)⟩, ⟨149, true, (93031/250000)⟩, ⟨378, true, (329567/1000000)⟩, ⟨139, true, (95093/250000)⟩, ⟨349, true, (192457/500000)⟩, ⟨129, true, (15199/40000)⟩, ⟨247, true, (44917/125000)⟩, ⟨124, true, (453727/1000000)⟩, ⟨245, true, (185059/500000)⟩, ⟨58, true, (11081/25000)⟩, ⟨56, true, (92289/250000)⟩, ⟨38, true, (342213/1000000)⟩, ⟨35, true, (44877/100000)⟩, ⟨28, true, (14459/40000)⟩, ⟨479, false, (351991/1000000)⟩, ⟨37, true, (47431/250000)⟩, ⟨27, true, (24631/125000)⟩, ⟨347, false, (523479/1000000)⟩, ⟨67, true, (141673/1000000)⟩, ⟨267, true, (1921/15625)⟩, ⟨26, true, (7019/40000)⟩, ⟨578, true, (95587/500000)⟩, ⟨457, true, (96713/500000)⟩, ⟨127, false, (351991/1000000)⟩, ⟨368, true, (127269/1000000)⟩, ⟨169, false, (51357/100000)⟩, ⟨469, true, (99457/500000)⟩, ⟨357, true, (83023/500000)⟩, ⟨179, true, (130591/1000000)⟩, ⟨134, false, (641893/1000000)⟩, ⟨258, true, (10489/31250)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 28, 32, 34, 35, 36, 38, 39, 43, 44, 46, 49, 51, 52, 53, 55, 56, 57, 59, 61, 62, 63, 64, 66, 70, 73, 74, 77, 84, 85, 86, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 77, [99, 0, 26, 92, 93, 9, 67], ⟨168, true, (25949/250000)⟩⟩, ⟨.polynomial 78, [23, 46, 25, 77, 26, 0, 51], ⟨689, true, (191133/1000000)⟩⟩, ⟨.polynomial 96, [102, 14, 90, 12, 34, 86, 70], ⟨379, true, (24093/250000)⟩⟩, ⟨.polynomial 79, [54, 13, 33, 87, 37, 76, 72], ⟨789, true, (156573/1000000)⟩⟩, ⟨.polynomial 80, [45, 10, 91], ⟨24, true, (388101/1000000)⟩⟩, ⟨.polynomial 97, [73, 97, 14], ⟨26, false, (24033/62500)⟩⟩, ⟨.polynomial 97, [47, 98, 15], ⟨28, true, (366529/1000000)⟩⟩, ⟨.polynomial 26, [74, 17, 91], ⟨27, false, (191839/500000)⟩⟩]
def state28 : List Endpoint := [⟨27, false, (191839/500000)⟩, ⟨28, true, (366529/1000000)⟩, ⟨26, false, (24033/62500)⟩, ⟨24, true, (388101/1000000)⟩, ⟨789, true, (156573/1000000)⟩, ⟨379, true, (24093/250000)⟩, ⟨689, true, (191133/1000000)⟩, ⟨168, true, (25949/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [45, 18, 92], ⟨29, true, (48619/125000)⟩⟩, ⟨.polynomial 81, [16, 15, 91], ⟨34, true, (348581/1000000)⟩⟩, ⟨.polynomial 82, [17, 102, 55], ⟨38, true, (5566/15625)⟩⟩, ⟨.polynomial 27, [47, 21, 8], ⟨39, true, (77/200)⟩⟩, ⟨.polynomial 28, [20, 108, 55], ⟨45, true, (110387/250000)⟩⟩, ⟨.polynomial 29, [21, 23, 26], ⟨49, true, (209223/500000)⟩⟩, ⟨.polynomial 83, [110, 19, 56], ⟨58, true, (5581/12500)⟩⟩, ⟨.polynomial 84, [68, 59, 92], ⟨124, false, (855991/1000000)⟩⟩]
def state29 : List Endpoint := [⟨124, false, (855991/1000000)⟩, ⟨58, true, (5581/12500)⟩, ⟨49, true, (209223/500000)⟩, ⟨45, true, (110387/250000)⟩, ⟨39, true, (77/200)⟩, ⟨38, true, (5566/15625)⟩, ⟨34, true, (348581/1000000)⟩, ⟨29, true, (48619/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 32, [103, 20, 63], ⟨249, true, (445819/1000000)⟩⟩, ⟨.polynomial 33, [102, 26, 18], ⟨258, true, (360519/1000000)⟩⟩, ⟨.polynomial 35, [32, 102, 67], ⟨129, true, (6124/15625)⟩⟩, ⟨.polynomial 36, [28, 23, 17], ⟨289, true, (110773/250000)⟩⟩, ⟨.polynomial 98, [58, 17, 55], ⟨349, false, (389549/500000)⟩⟩, ⟨.polynomial 99, [69, 32, 23], ⟨135, true, (430653/1000000)⟩⟩, ⟨.polynomial 38, [65, 99, 24], ⟨145, true, (97079/250000)⟩⟩, ⟨.polynomial 39, [100, 36, 72], ⟨149, true, (388011/1000000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (388011/1000000)⟩, ⟨145, true, (97079/250000)⟩, ⟨135, true, (430653/1000000)⟩, ⟨349, false, (389549/500000)⟩, ⟨289, true, (110773/250000)⟩, ⟨129, true, (6124/15625)⟩, ⟨258, true, (360519/1000000)⟩, ⟨249, true, (445819/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [26, 66, 95], ⟨158, true, (24129/62500)⟩⟩, ⟨.polynomial 41, [96, 74, 21], ⟨189, true, (95041/250000)⟩⟩, ⟨.polynomial 100, [57, 91], ⟨46, true, (24033/200000)⟩⟩, ⟨.polynomial 43, [8, 73], ⟨126, true, (97587/500000)⟩⟩, ⟨.polynomial 44, [5], ⟨134, false, (152921/250000)⟩⟩, ⟨.polynomial 101, [7], ⟨345, false, (569347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [100, 117, 3, 71, 19, 118, 111], ⟨368, true, (64239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [101, 118, 4, 72, 126, 47, 109], ⟨569, true, (50493/500000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (50493/500000)⟩, ⟨368, true, (64239/500000)⟩, ⟨345, false, (569347/1000000)⟩, ⟨134, false, (152921/250000)⟩, ⟨126, true, (97587/500000)⟩, ⟨46, true, (24033/200000)⟩, ⟨189, true, (95041/250000)⟩, ⟨158, true, (24129/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [101, 35, 128, 69, 49, 118, 111], ⟨478, true, (50373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [102, 36, 129, 70, 126, 14, 107], ⟨179, true, (133291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [102, 43, 126, 75, 21, 63, 113], ⟨456, true, (6161/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [103, 44, 127, 76, 53, 63, 54], ⟨146, true, (92537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [104, 45, 128, 77, 44, 63, 3], ⟨467, true, (151791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [104, 121, 47, 74, 70, 57, 52], ⟨357, true, (178377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [105, 122, 48, 75, 45, 127, 118], ⟨367, true, (4997/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [106, 123, 49, 76, 70, 124, 7], ⟨567, true, (70177/500000)⟩⟩]
def state32 : List Endpoint := [⟨567, true, (70177/500000)⟩, ⟨367, true, (4997/50000)⟩, ⟨357, true, (178377/1000000)⟩, ⟨467, true, (151791/1000000)⟩, ⟨146, true, (92537/500000)⟩, ⟨456, true, (6161/31250)⟩, ⟨179, true, (133291/1000000)⟩, ⟨478, true, (50373/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨567, true, (70177/500000)⟩, ⟨367, true, (4997/50000)⟩, ⟨357, true, (178377/1000000)⟩, ⟨467, true, (151791/1000000)⟩, ⟨146, true, (92537/500000)⟩, ⟨456, true, (6161/31250)⟩, ⟨179, true, (133291/1000000)⟩, ⟨368, true, (64239/500000)⟩, ⟨345, false, (569347/1000000)⟩, ⟨134, false, (152921/250000)⟩, ⟨126, true, (97587/500000)⟩, ⟨46, true, (24033/200000)⟩, ⟨189, true, (95041/250000)⟩, ⟨158, true, (24129/62500)⟩, ⟨149, true, (388011/1000000)⟩, ⟨145, true, (97079/250000)⟩, ⟨349, false, (389549/500000)⟩, ⟨289, true, (110773/250000)⟩, ⟨129, true, (6124/15625)⟩, ⟨258, true, (360519/1000000)⟩, ⟨249, true, (445819/1000000)⟩, ⟨124, false, (855991/1000000)⟩, ⟨58, true, (5581/12500)⟩, ⟨49, true, (209223/500000)⟩, ⟨39, true, (77/200)⟩, ⟨34, true, (348581/1000000)⟩, ⟨29, true, (48619/125000)⟩, ⟨27, false, (191839/500000)⟩, ⟨28, true, (366529/1000000)⟩, ⟨26, false, (24033/62500)⟩, ⟨24, true, (388101/1000000)⟩, ⟨379, true, (24093/250000)⟩, ⟨689, true, (191133/1000000)⟩, ⟨168, true, (25949/250000)⟩, ⟨157, true, (10189/100000)⟩, ⟨257, true, (15763/100000)⟩, ⟨269, true, (30781/200000)⟩, ⟨36, true, (27191/200000)⟩, ⟨47, true, (77561/500000)⟩, ⟨268, true, (49027/500000)⟩, ⟨79, true, (12363/125000)⟩, ⟨137, true, (162717/1000000)⟩, ⟨127, true, (33669/200000)⟩, ⟨259, true, (138859/1000000)⟩, ⟨48, true, (12691/100000)⟩, ⟨14, true, (144451/1000000)⟩, ⟨235, true, (126269/1000000)⟩, ⟨18, true, (62131/500000)⟩, ⟨378, true, (329567/1000000)⟩, ⟨349, true, (192457/500000)⟩, ⟨247, true, (44917/125000)⟩, ⟨124, true, (453727/1000000)⟩, ⟨245, true, (185059/500000)⟩, ⟨56, true, (92289/250000)⟩, ⟨67, true, (141673/1000000)⟩, ⟨267, true, (1921/15625)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37, 38, 39, 42, 43, 44, 47, 48, 49, 50, 51, 54, 56, 57, 58, 60, 61, 63, 65, 67, 68, 69, 71, 79, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 7, 96, 37, 23, 49, 79], ⟨469, true, (21281/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [59, 1, 55, 101, 105, 47, 94], ⟨237, true, (20179/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 2, 56, 102, 46, 85, 82], ⟨478, true, (25243/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [24, 7, 13, 94, 68, 63], ⟨169, false, (64131/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [61, 7, 59, 95, 107, 49, 102], ⟨16, true, (20719/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [62, 8, 60, 96, 97, 90, 53], ⟨368, true, (32463/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [63, 9, 61, 97, 49, 88, 83], ⟨569, true, (104659/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [72, 13, 95, 49, 72], ⟨127, false, (349291/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, false, (349291/1000000)⟩, ⟨569, true, (104659/1000000)⟩, ⟨368, true, (32463/250000)⟩, ⟨16, true, (20719/200000)⟩, ⟨169, false, (64131/125000)⟩, ⟨478, true, (25243/250000)⟩, ⟨237, true, (20179/200000)⟩, ⟨469, true, (21281/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [73, 14, 96, 50, 60, 23, 90], ⟨457, true, (204889/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [74, 15, 97, 51, 29, 23], ⟨479, true, (82967/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [75, 16, 98, 52, 29, 23, 86], ⟨578, true, (202303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [76, 17, 99, 53, 28, 23], ⟨789, true, (82017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [28, 11, 96, 98, 10, 62, 100], ⟨267, true, (31737/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [75, 45, 97, 7, 117, 41, 39], ⟨26, true, (92781/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 48, 95, 5, 25, 67, 9], ⟨67, true, (37359/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 49, 96, 6, 59, 37, 62], ⟨78, true, (176793/1000000)⟩⟩]
def state34 : List Endpoint := [⟨78, true, (176793/1000000)⟩, ⟨67, true, (37359/250000)⟩, ⟨26, true, (92781/500000)⟩, ⟨267, true, (31737/250000)⟩, ⟨789, true, (82017/500000)⟩, ⟨578, true, (202303/1000000)⟩, ⟨479, true, (82967/500000)⟩, ⟨457, true, (204889/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [77, 50, 97, 7, 24, 25], ⟨347, false, (496563/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [77, 23, 7, 98, 47, 120, 43], ⟨27, true, (52289/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [78, 24, 8, 99, 43, 120, 42], ⟨37, true, (99683/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [79, 25, 9, 100, 70, 37], ⟨127, true, (168399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [80, 26, 10, 101, 80], ⟨479, false, (349291/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [81, 27, 11, 102, 101, 54, 53], ⟨678, true, (3499/31250)⟩⟩, ⟨.polynomial 45, [4, 122, 57], ⟨25, true, (229893/500000)⟩⟩, ⟨.polynomial 0, [9, 119, 62], ⟨28, true, (47077/125000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (47077/125000)⟩, ⟨25, true, (229893/500000)⟩, ⟨678, true, (3499/31250)⟩, ⟨479, false, (349291/1000000)⟩, ⟨127, true, (168399/1000000)⟩, ⟨37, true, (99683/500000)⟩, ⟨27, true, (52289/250000)⟩, ⟨347, false, (496563/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨28, true, (47077/125000)⟩, ⟨25, true, (229893/500000)⟩, ⟨678, true, (3499/31250)⟩, ⟨479, false, (349291/1000000)⟩, ⟨127, true, (168399/1000000)⟩, ⟨37, true, (99683/500000)⟩, ⟨27, true, (52289/250000)⟩, ⟨347, false, (496563/1000000)⟩, ⟨78, true, (176793/1000000)⟩, ⟨67, true, (37359/250000)⟩, ⟨26, true, (92781/500000)⟩, ⟨267, true, (31737/250000)⟩, ⟨789, true, (82017/500000)⟩, ⟨578, true, (202303/1000000)⟩, ⟨479, true, (82967/500000)⟩, ⟨457, true, (204889/1000000)⟩, ⟨127, false, (349291/1000000)⟩, ⟨569, true, (104659/1000000)⟩, ⟨368, true, (32463/250000)⟩, ⟨169, false, (64131/125000)⟩, ⟨478, true, (25243/250000)⟩, ⟨469, true, (21281/100000)⟩, ⟨567, true, (70177/500000)⟩, ⟨367, true, (4997/50000)⟩, ⟨357, true, (178377/1000000)⟩, ⟨467, true, (151791/1000000)⟩, ⟨146, true, (92537/500000)⟩, ⟨456, true, (6161/31250)⟩, ⟨179, true, (133291/1000000)⟩, ⟨345, false, (569347/1000000)⟩, ⟨134, false, (152921/250000)⟩, ⟨126, true, (97587/500000)⟩, ⟨289, true, (110773/250000)⟩, ⟨27, false, (191839/500000)⟩, ⟨26, false, (24033/62500)⟩, ⟨379, true, (24093/250000)⟩, ⟨689, true, (191133/1000000)⟩, ⟨168, true, (25949/250000)⟩, ⟨157, true, (10189/100000)⟩, ⟨269, true, (30781/200000)⟩, ⟨36, true, (27191/200000)⟩, ⟨47, true, (77561/500000)⟩, ⟨268, true, (49027/500000)⟩, ⟨79, true, (12363/125000)⟩, ⟨137, true, (162717/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 41, 51, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 1, [6, 43, 77], ⟨29, true, (20053/50000)⟩⟩, ⟨.polynomial 86, [6, 90, 25], ⟨35, true, (470743/1000000)⟩⟩, ⟨.polynomial 46, [42, 87, 20], ⟨38, true, (358807/1000000)⟩⟩, ⟨.polynomial 47, [8, 46, 38], ⟨39, true, (197321/500000)⟩⟩, ⟨.polynomial 48, [45, 93, 19], ⟨45, true, (453011/1000000)⟩⟩, ⟨.polynomial 50, [94, 14, 27], ⟨56, true, (38279/100000)⟩⟩, ⟨.polynomial 51, [95, 14, 19], ⟨58, true, (14753/31250)⟩⟩, ⟨.polynomial 53, [15, 50, 19], ⟨89, true, (439731/1000000)⟩⟩]
def state36 : List Endpoint := [⟨89, true, (439731/1000000)⟩, ⟨58, true, (14753/31250)⟩, ⟨56, true, (38279/100000)⟩, ⟨45, true, (453011/1000000)⟩, ⟨39, true, (197321/500000)⟩, ⟨38, true, (358807/1000000)⟩, ⟨35, true, (470743/1000000)⟩, ⟨29, true, (20053/50000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [88, 86, 35], ⟨245, true, (23947/62500)⟩⟩, ⟨.polynomial 87, [89, 40, 35], ⟨124, true, (14789/31250)⟩⟩, ⟨.polynomial 55, [90, 21, 35], ⟨247, true, (371739/1000000)⟩⟩, ⟨.polynomial 56, [91, 50, 32], ⟨249, true, (91943/200000)⟩⟩, ⟨.polynomial 57, [43, 54, 49], ⟨128, true, (12407/31250)⟩⟩, ⟨.polynomial 2, [17, 90, 41], ⟨129, true, (39469/100000)⟩⟩, ⟨.polynomial 58, [25, 56, 16], ⟨278, true, (33697/100000)⟩⟩, ⟨.polynomial 59, [90, 38, 40], ⟨347, true, (344731/1000000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (344731/1000000)⟩, ⟨278, true, (33697/100000)⟩, ⟨129, true, (39469/100000)⟩, ⟨128, true, (12407/31250)⟩, ⟨249, true, (91943/200000)⟩, ⟨247, true, (371739/1000000)⟩, ⟨124, true, (14789/31250)⟩, ⟨245, true, (23947/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [91, 89, 37], ⟨349, true, (39881/100000)⟩⟩, ⟨.polynomial 61, [61, 52, 45], ⟨139, true, (19619/50000)⟩⟩, ⟨.polynomial 62, [41, 36, 20], ⟨378, true, (1068/3125)⟩⟩, ⟨.polynomial 63, [34, 89, 57], ⟨145, true, (399779/1000000)⟩⟩, ⟨.polynomial 64, [90, 34, 48], ⟨149, true, (15689/40000)⟩⟩, ⟨.polynomial 102, [85, 49, 33], ⟨189, true, (15613/40000)⟩⟩, ⟨.polynomial 89, [114, 30, 22, 109, 55], ⟨18, true, (134141/1000000)⟩⟩, ⟨.polynomial 66, [116, 101, 24, 105, 57], ⟨235, true, (66847/500000)⟩⟩]
def state38 : List Endpoint := [⟨235, true, (66847/500000)⟩, ⟨18, true, (134141/1000000)⟩, ⟨189, true, (15613/40000)⟩, ⟨149, true, (15689/40000)⟩, ⟨145, true, (399779/1000000)⟩, ⟨378, true, (1068/3125)⟩, ⟨139, true, (19619/50000)⟩, ⟨349, true, (39881/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 103, [117, 56, 23, 105, 85], ⟨239, true, (68197/500000)⟩⟩, ⟨.polynomial 4, [101, 97, 99, 5, 54], ⟨148, true, (33657/250000)⟩⟩, ⟨.polynomial 5, [118, 96, 113, 16, 42], ⟨14, true, (30153/200000)⟩⟩, ⟨.polynomial 104, [71, 47, 8, 97, 34], ⟨178, true, (48547/500000)⟩⟩, ⟨.polynomial 68, [25, 100, 21, 102, 80], ⟨48, true, (134253/1000000)⟩⟩, ⟨.polynomial 69, [17, 95, 106, 100, 32], ⟨259, true, (73581/500000)⟩⟩, ⟨.polynomial 92, [13, 96, 65, 101, 33], ⟨359, true, (32961/250000)⟩⟩, ⟨.polynomial 6, [21, 120, 101, 32, 20, 121, 89], ⟨127, true, (8793/50000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (8793/50000)⟩, ⟨359, true, (32961/250000)⟩, ⟨259, true, (73581/500000)⟩, ⟨48, true, (134253/1000000)⟩, ⟨178, true, (48547/500000)⟩, ⟨14, true, (30153/200000)⟩, ⟨148, true, (33657/250000)⟩, ⟨239, true, (68197/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 7, [21, 120, 109, 27, 20, 121, 94], ⟨479, true, (173123/1000000)⟩⟩, ⟨.polynomial 8, [18, 121, 65, 122, 110, 26, 95], ⟨789, true, (168769/1000000)⟩⟩, ⟨.polynomial 9, [110, 123, 104, 32, 18, 124, 92], ⟨137, true, (33423/200000)⟩⟩, ⟨.polynomial 93, [102, 76, 14, 124, 106, 122, 85], ⟨79, true, (12933/125000)⟩⟩, ⟨.polynomial 105, [120, 121, 116, 33, 118, 7, 97], ⟨346, true, (94693/1000000)⟩⟩, ⟨.polynomial 94, [57, 119, 18, 117, 111, 48, 44], ⟨268, true, (106693/1000000)⟩⟩, ⟨.polynomial 17, [11, 115, 108, 37, 125, 26, 92], ⟨47, true, (2043/12500)⟩⟩, ⟨.polynomial 71, [39, 112, 31, 121, 38, 57, 92], ⟨36, true, (73017/500000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (73017/500000)⟩, ⟨47, true, (2043/12500)⟩, ⟨268, true, (106693/1000000)⟩, ⟨346, true, (94693/1000000)⟩, ⟨79, true, (12933/125000)⟩, ⟨137, true, (33423/200000)⟩, ⟨789, true, (168769/1000000)⟩, ⟨479, true, (173123/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨36, true, (73017/500000)⟩, ⟨47, true, (2043/12500)⟩, ⟨268, true, (106693/1000000)⟩, ⟨346, true, (94693/1000000)⟩, ⟨79, true, (12933/125000)⟩, ⟨137, true, (33423/200000)⟩, ⟨789, true, (168769/1000000)⟩, ⟨479, true, (173123/1000000)⟩, ⟨127, true, (8793/50000)⟩, ⟨359, true, (32961/250000)⟩, ⟨259, true, (73581/500000)⟩, ⟨48, true, (134253/1000000)⟩, ⟨178, true, (48547/500000)⟩, ⟨14, true, (30153/200000)⟩, ⟨148, true, (33657/250000)⟩, ⟨239, true, (68197/500000)⟩, ⟨235, true, (66847/500000)⟩, ⟨18, true, (134141/1000000)⟩, ⟨189, true, (15613/40000)⟩, ⟨149, true, (15689/40000)⟩, ⟨145, true, (399779/1000000)⟩, ⟨378, true, (1068/3125)⟩, ⟨139, true, (19619/50000)⟩, ⟨349, true, (39881/100000)⟩, ⟨129, true, (39469/100000)⟩, ⟨128, true, (12407/31250)⟩, ⟨247, true, (371739/1000000)⟩, ⟨124, true, (14789/31250)⟩, ⟨245, true, (23947/62500)⟩, ⟨56, true, (38279/100000)⟩, ⟨45, true, (453011/1000000)⟩, ⟨39, true, (197321/500000)⟩, ⟨38, true, (358807/1000000)⟩, ⟨35, true, (470743/1000000)⟩, ⟨25, true, (229893/500000)⟩, ⟨479, false, (349291/1000000)⟩, ⟨37, true, (99683/500000)⟩, ⟨27, true, (52289/250000)⟩, ⟨347, false, (496563/1000000)⟩, ⟨67, true, (37359/250000)⟩, ⟨26, true, (92781/500000)⟩, ⟨267, true, (31737/250000)⟩, ⟨578, true, (202303/1000000)⟩, ⟨457, true, (204889/1000000)⟩, ⟨127, false, (349291/1000000)⟩, ⟨569, true, (104659/1000000)⟩, ⟨368, true, (32463/250000)⟩, ⟨169, false, (64131/125000)⟩, ⟨469, true, (21281/100000)⟩, ⟨357, true, (178377/1000000)⟩, ⟨146, true, (92537/500000)⟩, ⟨179, true, (133291/1000000)⟩, ⟨134, false, (152921/250000)⟩, ⟨689, true, (191133/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 31, 34, 35, 36, 37, 38, 41, 43, 45, 46, 47, 49, 50, 51, 53, 55, 56, 57, 58, 59, 61, 64, 66, 68, 70, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 106, [25, 81, 18, 88, 24, 46, 62], ⟨136, true, (71007/500000)⟩⟩, ⟨.polynomial 72, [78, 32, 92, 24, 12, 82, 61], ⟨46, true, (62519/500000)⟩⟩, ⟨.polynomial 73, [38, 16, 23, 15, 34, 80, 54], ⟨78, true, (182667/1000000)⟩⟩, ⟨.polynomial 95, [91, 22, 84, 30, 18, 53, 55], ⟨269, true, (172853/1000000)⟩⟩, ⟨.polynomial 22, [78, 31, 87, 24, 14, 82, 62], ⟨257, true, (164837/1000000)⟩⟩, ⟨.polynomial 74, [103, 79, 29, 100, 97, 0, 74], ⟨157, true, (13179/125000)⟩⟩, ⟨.polynomial 75, [34, 97, 36, 8, 40, 83, 78], ⟨568, true, (183661/1000000)⟩⟩, ⟨.polynomial 77, [105, 60, 31, 98, 99, 9, 76], ⟨168, true, (111893/1000000)⟩⟩]
def state41 : List Endpoint := [⟨168, true, (111893/1000000)⟩, ⟨568, true, (183661/1000000)⟩, ⟨157, true, (13179/125000)⟩, ⟨257, true, (164837/1000000)⟩, ⟨269, true, (172853/1000000)⟩, ⟨78, true, (182667/1000000)⟩, ⟨46, true, (62519/500000)⟩, ⟨136, true, (71007/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 78, [27, 54, 30, 85, 31, 0, 60], ⟨689, true, (215873/1000000)⟩⟩, ⟨.polynomial 96, [108, 15, 96, 13, 41, 92, 79], ⟨379, true, (2549/25000)⟩⟩, ⟨.polynomial 80, [50, 8, 96], ⟨24, true, (1009/2500)⟩⟩, ⟨.polynomial 97, [81, 102, 13], ⟨26, false, (375889/1000000)⟩⟩, ⟨.polynomial 97, [52, 103, 14], ⟨28, true, (77051/200000)⟩⟩, ⟨.polynomial 26, [82, 17, 96], ⟨27, false, (189559/500000)⟩⟩, ⟨.polynomial 26, [51, 18, 97], ⟨29, true, (20281/50000)⟩⟩, ⟨.polynomial 81, [15, 13, 18], ⟨34, true, (73153/200000)⟩⟩]
def state42 : List Endpoint := [⟨34, true, (73153/200000)⟩, ⟨29, true, (20281/50000)⟩, ⟨27, false, (189559/500000)⟩, ⟨28, true, (77051/200000)⟩, ⟨26, false, (375889/1000000)⟩, ⟨24, true, (1009/2500)⟩, ⟨379, true, (2549/25000)⟩, ⟨689, true, (215873/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 82, [16, 107, 62], ⟨38, true, (184443/500000)⟩⟩, ⟨.polynomial 27, [53, 21, 7], ⟨39, true, (40479/100000)⟩⟩, ⟨.polynomial 28, [19, 113, 61], ⟨45, true, (461329/1000000)⟩⟩, ⟨.polynomial 29, [20, 23, 26], ⟨49, true, (440027/1000000)⟩⟩, ⟨.polynomial 83, [115, 17, 62], ⟨58, true, (47797/100000)⟩⟩, ⟨.polynomial 84, [76, 65, 99], ⟨124, false, (853291/1000000)⟩⟩, ⟨.polynomial 32, [108, 18, 70], ⟨249, true, (478663/1000000)⟩⟩, ⟨.polynomial 33, [107, 25, 16], ⟨258, true, (191677/500000)⟩⟩]
def state43 : List Endpoint := [⟨258, true, (191677/500000)⟩, ⟨249, true, (478663/1000000)⟩, ⟨124, false, (853291/1000000)⟩, ⟨58, true, (47797/100000)⟩, ⟨49, true, (440027/1000000)⟩, ⟨45, true, (461329/1000000)⟩, ⟨39, true, (40479/100000)⟩, ⟨38, true, (184443/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [32, 107, 75], ⟨129, true, (402151/1000000)⟩⟩, ⟨.polynomial 36, [27, 21, 16], ⟨289, true, (495419/1000000)⟩⟩, ⟨.polynomial 37, [29, 107, 74], ⟨349, true, (400503/1000000)⟩⟩, ⟨.polynomial 98, [65, 17, 62], ⟨349, false, (371947/500000)⟩⟩, ⟨.polynomial 99, [77, 33, 22], ⟨135, true, (112731/250000)⟩⟩, ⟨.polynomial 38, [72, 107, 23], ⟨145, true, (403321/1000000)⟩⟩, ⟨.polynomial 39, [108, 37, 81], ⟨149, true, (199707/500000)⟩⟩, ⟨.polynomial 40, [25, 73, 43], ⟨158, true, (404829/1000000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (404829/1000000)⟩, ⟨149, true, (199707/500000)⟩, ⟨145, true, (403321/1000000)⟩, ⟨135, true, (112731/250000)⟩, ⟨349, false, (371947/500000)⟩, ⟨349, true, (400503/1000000)⟩, ⟨289, true, (495419/1000000)⟩, ⟨129, true, (402151/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 41, [44, 83, 38], ⟨189, true, (199577/500000)⟩⟩, ⟨.polynomial 43, [8, 80], ⟨126, true, (100233/500000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (596679/1000000)⟩⟩, ⟨.polynomial 101, [6], ⟨345, false, (137269/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [108, 122, 34, 76, 19, 123, 118], ⟨368, true, (16273/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [108, 32, 132, 74, 48, 122, 117], ⟨478, true, (20571/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [109, 33, 133, 75, 130, 13, 113], ⟨179, true, (33667/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [109, 41, 130, 79, 20, 67, 119], ⟨456, true, (52039/250000)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (52039/250000)⟩, ⟨179, true, (33667/250000)⟩, ⟨478, true, (20571/200000)⟩, ⟨368, true, (16273/125000)⟩, ⟨345, false, (137269/250000)⟩, ⟨134, false, (596679/1000000)⟩, ⟨126, true, (100233/500000)⟩, ⟨189, true, (199577/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨456, true, (52039/250000)⟩, ⟨179, true, (33667/250000)⟩, ⟨478, true, (20571/200000)⟩, ⟨368, true, (16273/125000)⟩, ⟨345, false, (137269/250000)⟩, ⟨134, false, (596679/1000000)⟩, ⟨126, true, (100233/500000)⟩, ⟨189, true, (199577/500000)⟩, ⟨158, true, (404829/1000000)⟩, ⟨149, true, (199707/500000)⟩, ⟨145, true, (403321/1000000)⟩, ⟨349, false, (371947/500000)⟩, ⟨349, true, (400503/1000000)⟩, ⟨289, true, (495419/1000000)⟩, ⟨258, true, (191677/500000)⟩, ⟨249, true, (478663/1000000)⟩, ⟨124, false, (853291/1000000)⟩, ⟨58, true, (47797/100000)⟩, ⟨49, true, (440027/1000000)⟩, ⟨39, true, (40479/100000)⟩, ⟨34, true, (73153/200000)⟩, ⟨29, true, (20281/50000)⟩, ⟨27, false, (189559/500000)⟩, ⟨28, true, (77051/200000)⟩, ⟨26, false, (375889/1000000)⟩, ⟨24, true, (1009/2500)⟩, ⟨379, true, (2549/25000)⟩, ⟨689, true, (215873/1000000)⟩, ⟨168, true, (111893/1000000)⟩, ⟨157, true, (13179/125000)⟩, ⟨257, true, (164837/1000000)⟩, ⟨269, true, (172853/1000000)⟩, ⟨46, true, (62519/500000)⟩, ⟨136, true, (71007/500000)⟩, ⟨36, true, (73017/500000)⟩, ⟨47, true, (2043/12500)⟩, ⟨268, true, (106693/1000000)⟩, ⟨346, true, (94693/1000000)⟩, ⟨79, true, (12933/125000)⟩, ⟨137, true, (33423/200000)⟩, ⟨479, true, (173123/1000000)⟩, ⟨127, true, (8793/50000)⟩, ⟨359, true, (32961/250000)⟩, ⟨259, true, (73581/500000)⟩, ⟨48, true, (134253/1000000)⟩, ⟨178, true, (48547/500000)⟩, ⟨14, true, (30153/200000)⟩, ⟨148, true, (33657/250000)⟩, ⟨235, true, (66847/500000)⟩, ⟨18, true, (134141/1000000)⟩, ⟨378, true, (1068/3125)⟩, ⟨247, true, (371739/1000000)⟩, ⟨124, true, (14789/31250)⟩, ⟨245, true, (23947/62500)⟩, ⟨56, true, (38279/100000)⟩, ⟨35, true, (470743/1000000)⟩, ⟨27, true, (52289/250000)⟩, ⟨67, true, (37359/250000)⟩, ⟨26, true, (92781/500000)⟩, ⟨267, true, (31737/250000)⟩, ⟨569, true, (104659/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 61, 66, 67, 68, 69, 73, 77, 79, 80, 81, 85, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 36, 97, 58, 46, 52, 47], ⟨146, true, (192331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 37, 98, 59, 36, 52, 3], ⟨467, true, (15753/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [78, 92, 40, 58, 57, 50, 44], ⟨357, true, (93467/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [79, 93, 41, 59, 37, 97, 91], ⟨367, true, (101569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [80, 94, 42, 60, 58, 95, 64], ⟨567, true, (144059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [80, 8, 102, 39, 23, 17, 88], ⟨469, true, (110587/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [69, 1, 63, 107, 111, 54, 100], ⟨237, true, (51593/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [70, 2, 64, 108, 51, 94, 91], ⟨478, true, (51477/500000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (51477/500000)⟩, ⟨237, true, (51593/500000)⟩, ⟨469, true, (110587/500000)⟩, ⟨567, true, (144059/1000000)⟩, ⟨367, true, (101569/1000000)⟩, ⟨357, true, (93467/500000)⟩, ⟨467, true, (15753/100000)⟩, ⟨146, true, (192331/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [79, 8, 99, 100, 98, 48, 89], ⟨679, true, (103799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [25, 8, 15, 101, 79, 74], ⟨169, false, (10257/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [72, 8, 69, 102, 114, 56, 109], ⟨16, true, (105283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [73, 9, 70, 103, 104, 100, 61], ⟨368, true, (131751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [74, 10, 71, 104, 55, 98, 93], ⟨569, true, (107291/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [83, 14, 103, 54, 83], ⟨127, false, (173957/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [84, 15, 104, 55, 67, 24, 100], ⟨457, true, (105513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [85, 16, 105, 56, 30, 24], ⟨479, true, (176527/1000000)⟩⟩]
def state47 : List Endpoint := [⟨479, true, (176527/1000000)⟩, ⟨457, true, (105513/500000)⟩, ⟨127, false, (173957/500000)⟩, ⟨569, true, (107291/1000000)⟩, ⟨368, true, (131751/1000000)⟩, ⟨16, true, (105283/1000000)⟩, ⟨169, false, (10257/20000)⟩, ⟨679, true, (103799/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [86, 17, 106, 57, 30, 24, 96], ⟨578, true, (211317/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [87, 18, 107, 58, 30, 24], ⟨789, true, (36081/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [23, 17, 51, 55, 23], ⟨136, false, (61931/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [30, 13, 107, 56, 12, 70, 109], ⟨267, true, (1047/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [87, 47, 108, 8, 125, 43, 41], ⟨26, true, (192083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [87, 50, 106, 6, 53, 75, 10], ⟨67, true, (153739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [88, 51, 107, 7, 66, 39, 71], ⟨78, true, (37943/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [89, 52, 108, 8, 27, 28], ⟨347, false, (119923/250000)⟩⟩]
def state48 : List Endpoint := [⟨347, false, (119923/250000)⟩, ⟨78, true, (37943/200000)⟩, ⟨67, true, (153739/1000000)⟩, ⟨26, true, (192083/1000000)⟩, ⟨267, true, (1047/8000)⟩, ⟨136, false, (61931/200000)⟩, ⟨789, true, (36081/200000)⟩, ⟨578, true, (211317/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨347, false, (119923/250000)⟩, ⟨78, true, (37943/200000)⟩, ⟨67, true, (153739/1000000)⟩, ⟨26, true, (192083/1000000)⟩, ⟨267, true, (1047/8000)⟩, ⟨136, false, (61931/200000)⟩, ⟨789, true, (36081/200000)⟩, ⟨578, true, (211317/1000000)⟩, ⟨479, true, (176527/1000000)⟩, ⟨457, true, (105513/500000)⟩, ⟨127, false, (173957/500000)⟩, ⟨569, true, (107291/1000000)⟩, ⟨368, true, (131751/1000000)⟩, ⟨169, false, (10257/20000)⟩, ⟨679, true, (103799/1000000)⟩, ⟨478, true, (51477/500000)⟩, ⟨469, true, (110587/500000)⟩, ⟨567, true, (144059/1000000)⟩, ⟨367, true, (101569/1000000)⟩, ⟨357, true, (93467/500000)⟩, ⟨467, true, (15753/100000)⟩, ⟨146, true, (192331/1000000)⟩, ⟨456, true, (52039/250000)⟩, ⟨179, true, (33667/250000)⟩, ⟨345, false, (137269/250000)⟩, ⟨134, false, (596679/1000000)⟩, ⟨126, true, (100233/500000)⟩, ⟨289, true, (495419/1000000)⟩, ⟨39, true, (40479/100000)⟩, ⟨34, true, (73153/200000)⟩, ⟨29, true, (20281/50000)⟩, ⟨27, false, (189559/500000)⟩, ⟨26, false, (375889/1000000)⟩, ⟨24, true, (1009/2500)⟩, ⟨379, true, (2549/25000)⟩, ⟨689, true, (215873/1000000)⟩, ⟨168, true, (111893/1000000)⟩, ⟨157, true, (13179/125000)⟩, ⟨257, true, (164837/1000000)⟩, ⟨269, true, (172853/1000000)⟩, ⟨46, true, (62519/500000)⟩, ⟨136, true, (71007/500000)⟩, ⟨36, true, (73017/500000)⟩, ⟨47, true, (2043/12500)⟩, ⟨268, true, (106693/1000000)⟩, ⟨346, true, (94693/1000000)⟩, ⟨79, true, (12933/125000)⟩, ⟨137, true, (33423/200000)⟩, ⟨127, true, (8793/50000)⟩, ⟨178, true, (48547/500000)⟩, ⟨148, true, (33657/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 37, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 69, 71, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [54, 23, 8, 73, 33, 92, 30], ⟨27, true, (108091/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 24, 9, 74, 30, 92, 29], ⟨37, true, (51799/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [56, 25, 10, 75, 56], ⟨479, false, (173957/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 26, 11, 76, 75, 39, 38], ⟨678, true, (118647/1000000)⟩⟩, ⟨.polynomial 107, [7, 44, 84], ⟨24, true, (410121/1000000)⟩⟩, ⟨.polynomial 45, [4, 94, 43], ⟨25, true, (474019/1000000)⟩⟩, ⟨.polynomial 0, [9, 91, 50], ⟨28, true, (12243/31250)⟩⟩, ⟨.polynomial 1, [6, 53, 85], ⟨29, true, (206323/500000)⟩⟩]
def state49 : List Endpoint := [⟨29, true, (206323/500000)⟩, ⟨28, true, (12243/31250)⟩, ⟨25, true, (474019/1000000)⟩, ⟨24, true, (410121/1000000)⟩, ⟨678, true, (118647/1000000)⟩, ⟨479, false, (173957/500000)⟩, ⟨37, true, (51799/250000)⟩, ⟨27, true, (108091/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 86, [6, 97, 27], ⟨35, true, (48713/100000)⟩⟩, ⟨.polynomial 46, [51, 94, 21], ⟨38, true, (74157/200000)⟩⟩, ⟨.polynomial 47, [8, 56, 44], ⟨39, true, (20631/50000)⟩⟩, ⟨.polynomial 48, [54, 100, 20], ⟨45, true, (233733/500000)⟩⟩, ⟨.polynomial 50, [101, 14, 29], ⟨56, true, (195399/500000)⟩⟩, ⟨.polynomial 53, [14, 59, 19], ⟨89, true, (29599/62500)⟩⟩, ⟨.polynomial 54, [94, 93, 36], ⟨245, true, (98539/250000)⟩⟩, ⟨.polynomial 87, [95, 41, 36], ⟨124, true, (485797/1000000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (485797/1000000)⟩, ⟨245, true, (98539/250000)⟩, ⟨89, true, (29599/62500)⟩, ⟨56, true, (195399/500000)⟩, ⟨45, true, (233733/500000)⟩, ⟨39, true, (20631/50000)⟩, ⟨38, true, (74157/200000)⟩, ⟨35, true, (48713/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [96, 20, 36], ⟨247, true, (76281/200000)⟩⟩, ⟨.polynomial 56, [97, 56, 33], ⟨249, true, (487027/1000000)⟩⟩, ⟨.polynomial 57, [44, 62, 54], ⟨128, true, (104763/250000)⟩⟩, ⟨.polynomial 2, [67, 97, 42], ⟨129, true, (50441/125000)⟩⟩, ⟨.polynomial 108, [65, 61, 41], ⟨134, true, (214519/500000)⟩⟩, ⟨.polynomial 59, [66, 39, 41], ⟨347, true, (5528/15625)⟩⟩, ⟨.polynomial 60, [67, 98, 38], ⟨349, true, (408867/1000000)⟩⟩, ⟨.polynomial 61, [70, 57, 46], ⟨139, true, (403743/1000000)⟩⟩]
def state51 : List Endpoint := [⟨139, true, (403743/1000000)⟩, ⟨349, true, (408867/1000000)⟩, ⟨347, true, (5528/15625)⟩, ⟨134, true, (214519/500000)⟩, ⟨129, true, (50441/125000)⟩, ⟨128, true, (104763/250000)⟩, ⟨249, true, (487027/1000000)⟩, ⟨247, true, (76281/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [42, 36, 20], ⟨378, true, (351967/1000000)⟩⟩, ⟨.polynomial 63, [34, 98, 62], ⟨145, true, (204729/500000)⟩⟩, ⟨.polynomial 64, [99, 34, 49], ⟨149, true, (80839/200000)⟩⟩, ⟨.polynomial 102, [76, 50, 33], ⟨189, true, (412167/1000000)⟩⟩, ⟨.polynomial 89, [120, 29, 21, 115, 59], ⟨18, true, (142643/1000000)⟩⟩, ⟨.polynomial 66, [122, 108, 23, 111, 61], ⟨235, true, (2192/15625)⟩⟩, ⟨.polynomial 109, [113, 106, 112, 6, 35], ⟨239, true, (37297/250000)⟩⟩, ⟨.polynomial 110, [60, 106, 19, 108, 55], ⟨48, true, (17641/125000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (17641/125000)⟩, ⟨239, true, (37297/250000)⟩, ⟨235, true, (2192/15625)⟩, ⟨18, true, (142643/1000000)⟩, ⟨189, true, (412167/1000000)⟩, ⟨149, true, (80839/200000)⟩, ⟨145, true, (204729/500000)⟩, ⟨378, true, (351967/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 111, [116, 82, 16, 109, 57], ⟨248, true, (96701/1000000)⟩⟩, ⟨.polynomial 4, [12, 108, 110, 7, 57], ⟨148, true, (7101/50000)⟩⟩, ⟨.polynomial 5, [126, 107, 121, 18, 44], ⟨14, true, (38679/250000)⟩⟩, ⟨.polynomial 104, [82, 50, 10, 108, 35], ⟨178, true, (13013/125000)⟩⟩, ⟨.polynomial 69, [18, 105, 114, 110, 33], ⟨259, true, (31009/200000)⟩⟩, ⟨.polynomial 112, [115, 9, 64, 60, 96], ⟨789, true, (45627/250000)⟩⟩, ⟨.polynomial 92, [15, 107, 72, 112, 35], ⟨359, true, (136547/1000000)⟩⟩, ⟨.polynomial 7, [22, 127, 117, 27, 21, 128, 105], ⟨479, true, (36011/200000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (36011/200000)⟩, ⟨359, true, (136547/1000000)⟩, ⟨789, true, (45627/250000)⟩, ⟨259, true, (31009/200000)⟩, ⟨178, true, (13013/125000)⟩, ⟨14, true, (38679/250000)⟩, ⟨148, true, (7101/50000)⟩, ⟨248, true, (96701/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨479, true, (36011/200000)⟩, ⟨359, true, (136547/1000000)⟩, ⟨789, true, (45627/250000)⟩, ⟨259, true, (31009/200000)⟩, ⟨178, true, (13013/125000)⟩, ⟨14, true, (38679/250000)⟩, ⟨148, true, (7101/50000)⟩, ⟨248, true, (96701/1000000)⟩, ⟨48, true, (17641/125000)⟩, ⟨239, true, (37297/250000)⟩, ⟨235, true, (2192/15625)⟩, ⟨18, true, (142643/1000000)⟩, ⟨189, true, (412167/1000000)⟩, ⟨149, true, (80839/200000)⟩, ⟨145, true, (204729/500000)⟩, ⟨378, true, (351967/1000000)⟩, ⟨139, true, (403743/1000000)⟩, ⟨349, true, (408867/1000000)⟩, ⟨347, true, (5528/15625)⟩, ⟨134, true, (214519/500000)⟩, ⟨129, true, (50441/125000)⟩, ⟨128, true, (104763/250000)⟩, ⟨249, true, (487027/1000000)⟩, ⟨247, true, (76281/200000)⟩, ⟨124, true, (485797/1000000)⟩, ⟨245, true, (98539/250000)⟩, ⟨89, true, (29599/62500)⟩, ⟨56, true, (195399/500000)⟩, ⟨45, true, (233733/500000)⟩, ⟨39, true, (20631/50000)⟩, ⟨38, true, (74157/200000)⟩, ⟨35, true, (48713/100000)⟩, ⟨29, true, (206323/500000)⟩, ⟨28, true, (12243/31250)⟩, ⟨25, true, (474019/1000000)⟩, ⟨24, true, (410121/1000000)⟩, ⟨479, false, (173957/500000)⟩, ⟨37, true, (51799/250000)⟩, ⟨27, true, (108091/500000)⟩, ⟨347, false, (119923/250000)⟩, ⟨67, true, (153739/1000000)⟩, ⟨26, true, (192083/1000000)⟩, ⟨267, true, (1047/8000)⟩, ⟨578, true, (211317/1000000)⟩, ⟨457, true, (105513/500000)⟩, ⟨127, false, (173957/500000)⟩, ⟨569, true, (107291/1000000)⟩, ⟨368, true, (131751/1000000)⟩, ⟨169, false, (10257/20000)⟩, ⟨679, true, (103799/1000000)⟩, ⟨478, true, (51477/500000)⟩, ⟨469, true, (110587/500000)⟩, ⟨357, true, (93467/500000)⟩, ⟨146, true, (192331/1000000)⟩, ⟨179, true, (33667/250000)⟩, ⟨134, false, (596679/1000000)⟩, ⟨689, true, (215873/1000000)⟩, ⟨47, true, (2043/12500)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 47, 49, 50, 51, 52, 53, 54, 55, 56, 59, 61, 63, 65, 75, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 9, [19, 96, 80, 31, 18, 97, 70], ⟨137, true, (5349/31250)⟩⟩, ⟨.polynomial 93, [78, 58, 14, 97, 82, 95, 63], ⟨79, true, (53371/500000)⟩⟩, ⟨.polynomial 105, [93, 94, 89, 32, 91, 10, 74], ⟨346, true, (97739/1000000)⟩⟩, ⟨.polynomial 94, [53, 92, 18, 90, 87, 45, 42], ⟨268, true, (11357/100000)⟩⟩, ⟨.polynomial 17, [9, 89, 84, 36, 98, 26, 70], ⟨47, true, (170363/1000000)⟩⟩, ⟨.polynomial 71, [38, 88, 31, 94, 37, 52, 70], ⟨36, true, (30769/200000)⟩⟩, ⟨.polynomial 106, [27, 89, 18, 95, 26, 53, 71], ⟨136, true, (37213/250000)⟩⟩, ⟨.polynomial 72, [86, 36, 99, 24, 15, 90, 70], ⟨46, true, (129743/1000000)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (129743/1000000)⟩, ⟨136, true, (37213/250000)⟩, ⟨36, true, (30769/200000)⟩, ⟨47, true, (170363/1000000)⟩, ⟨268, true, (11357/100000)⟩, ⟨346, true, (97739/1000000)⟩, ⟨79, true, (53371/500000)⟩, ⟨137, true, (5349/31250)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 73, [45, 14, 23, 13, 38, 88, 63], ⟨78, true, (198371/1000000)⟩⟩, ⟨.polynomial 95, [98, 22, 92, 33, 18, 62, 64], ⟨269, true, (37361/200000)⟩⟩, ⟨.polynomial 22, [86, 34, 95, 24, 13, 90, 71], ⟨257, true, (84851/500000)⟩⟩, ⟨.polynomial 74, [110, 87, 31, 107, 104, 0, 82], ⟨157, true, (53823/500000)⟩⟩, ⟨.polynomial 113, [47, 0, 37, 106, 46, 92, 82], ⟨127, true, (180997/1000000)⟩⟩, ⟨.polynomial 75, [38, 105, 41, 9, 47, 92, 87], ⟨568, true, (193957/1000000)⟩⟩, ⟨.polynomial 77, [113, 70, 34, 106, 107, 10, 85], ⟨168, true, (11843/100000)⟩⟩, ⟨.polynomial 78, [28, 62, 31, 94, 32, 0, 70], ⟨689, true, (23333/100000)⟩⟩]
def state55 : List Endpoint := [⟨689, true, (23333/100000)⟩, ⟨168, true, (11843/100000)⟩, ⟨568, true, (193957/1000000)⟩, ⟨127, true, (180997/1000000)⟩, ⟨157, true, (53823/500000)⟩, ⟨257, true, (84851/500000)⟩, ⟨269, true, (37361/200000)⟩, ⟨78, true, (198371/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 96, [116, 18, 104, 14, 46, 101, 88], ⟨379, true, (21329/200000)⟩⟩, ⟨.polynomial 80, [58, 9, 104], ⟨24, true, (207413/500000)⟩⟩, ⟨.polynomial 97, [90, 110, 14], ⟨26, false, (92253/250000)⟩⟩, ⟨.polynomial 97, [60, 111, 15], ⟨28, true, (398653/1000000)⟩⟩, ⟨.polynomial 26, [91, 18, 105], ⟨27, false, (2349/6250)⟩⟩, ⟨.polynomial 26, [59, 19, 106], ⟨29, true, (103981/250000)⟩⟩, ⟨.polynomial 81, [16, 14, 19], ⟨34, true, (381327/1000000)⟩⟩, ⟨.polynomial 27, [60, 21, 6], ⟨39, true, (420583/1000000)⟩⟩]
def state56 : List Endpoint := [⟨39, true, (420583/1000000)⟩, ⟨34, true, (381327/1000000)⟩, ⟨29, true, (103981/250000)⟩, ⟨27, false, (2349/6250)⟩, ⟨28, true, (398653/1000000)⟩, ⟨26, false, (92253/250000)⟩, ⟨24, true, (207413/500000)⟩, ⟨379, true, (21329/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 28, [19, 120, 68], ⟨45, true, (474389/1000000)⟩⟩, ⟨.polynomial 29, [20, 23, 25], ⟨49, true, (11429/25000)⟩⟩, ⟨.polynomial 83, [122, 17, 69], ⟨58, true, (15709/31250)⟩⟩, ⟨.polynomial 84, [86, 72, 107], ⟨124, false, (425957/500000)⟩⟩, ⟨.polynomial 32, [115, 18, 79], ⟨249, true, (500979/1000000)⟩⟩, ⟨.polynomial 114, [88, 114, 65], ⟨249, false, (425957/500000)⟩⟩, ⟨.polynomial 33, [116, 26, 16], ⟨258, true, (400527/1000000)⟩⟩, ⟨.polynomial 35, [18, 116, 85], ⟨129, true, (81733/200000)⟩⟩]
def state57 : List Endpoint := [⟨129, true, (81733/200000)⟩, ⟨258, true, (400527/1000000)⟩, ⟨249, false, (425957/500000)⟩, ⟨249, true, (500979/1000000)⟩, ⟨124, false, (425957/500000)⟩, ⟨58, true, (15709/31250)⟩, ⟨49, true, (11429/25000)⟩, ⟨45, true, (474389/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 36, [28, 22, 16], ⟨289, true, (106741/200000)⟩⟩, ⟨.polynomial 115, [30, 26, 86], ⟨134, true, (219461/500000)⟩⟩, ⟨.polynomial 98, [73, 17, 70], ⟨349, false, (720961/1000000)⟩⟩, ⟨.polynomial 99, [87, 34, 23], ⟨135, true, (116437/250000)⟩⟩, ⟨.polynomial 38, [80, 116, 24], ⟨145, true, (51459/125000)⟩⟩, ⟨.polynomial 39, [117, 37, 91], ⟨149, true, (407723/1000000)⟩⟩, ⟨.polynomial 40, [26, 81, 42], ⟨158, true, (423067/1000000)⟩⟩, ⟨.polynomial 41, [43, 93, 41], ⟨189, true, (2633/6250)⟩⟩]
def state58 : List Endpoint := [⟨189, true, (2633/6250)⟩, ⟨158, true, (423067/1000000)⟩, ⟨149, true, (407723/1000000)⟩, ⟨145, true, (51459/125000)⟩, ⟨135, true, (116437/250000)⟩, ⟨349, false, (720961/1000000)⟩, ⟨134, true, (219461/500000)⟩, ⟨289, true, (106741/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨189, true, (2633/6250)⟩, ⟨158, true, (423067/1000000)⟩, ⟨149, true, (407723/1000000)⟩, ⟨145, true, (51459/125000)⟩, ⟨135, true, (116437/250000)⟩, ⟨349, false, (720961/1000000)⟩, ⟨134, true, (219461/500000)⟩, ⟨289, true, (106741/200000)⟩, ⟨129, true, (81733/200000)⟩, ⟨258, true, (400527/1000000)⟩, ⟨249, false, (425957/500000)⟩, ⟨249, true, (500979/1000000)⟩, ⟨124, false, (425957/500000)⟩, ⟨58, true, (15709/31250)⟩, ⟨49, true, (11429/25000)⟩, ⟨45, true, (474389/1000000)⟩, ⟨39, true, (420583/1000000)⟩, ⟨34, true, (381327/1000000)⟩, ⟨29, true, (103981/250000)⟩, ⟨27, false, (2349/6250)⟩, ⟨28, true, (398653/1000000)⟩, ⟨26, false, (92253/250000)⟩, ⟨24, true, (207413/500000)⟩, ⟨379, true, (21329/200000)⟩, ⟨689, true, (23333/100000)⟩, ⟨168, true, (11843/100000)⟩, ⟨127, true, (180997/1000000)⟩, ⟨157, true, (53823/500000)⟩, ⟨257, true, (84851/500000)⟩, ⟨269, true, (37361/200000)⟩, ⟨46, true, (129743/1000000)⟩, ⟨136, true, (37213/250000)⟩, ⟨36, true, (30769/200000)⟩, ⟨47, true, (170363/1000000)⟩, ⟨268, true, (11357/100000)⟩, ⟨346, true, (97739/1000000)⟩, ⟨79, true, (53371/500000)⟩, ⟨137, true, (5349/31250)⟩, ⟨479, true, (36011/200000)⟩, ⟨359, true, (136547/1000000)⟩, ⟨259, true, (31009/200000)⟩, ⟨178, true, (13013/125000)⟩, ⟨14, true, (38679/250000)⟩, ⟨148, true, (7101/50000)⟩, ⟨248, true, (96701/1000000)⟩, ⟨48, true, (17641/125000)⟩, ⟨239, true, (37297/250000)⟩, ⟨235, true, (2192/15625)⟩, ⟨18, true, (142643/1000000)⟩, ⟨378, true, (351967/1000000)⟩, ⟨247, true, (76281/200000)⟩, ⟨124, true, (485797/1000000)⟩, ⟨245, true, (98539/250000)⟩, ⟨56, true, (195399/500000)⟩, ⟨35, true, (48713/100000)⟩, ⟨27, true, (108091/500000)⟩, ⟨347, false, (119923/250000)⟩, ⟨67, true, (153739/1000000)⟩, ⟨26, true, (192083/1000000)⟩, ⟨267, true, (1047/8000)⟩, ⟨457, true, (105513/500000)⟩, ⟨569, true, (107291/1000000)⟩, ⟨169, false, (10257/20000)⟩, ⟨679, true, (103799/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 63, 64, 65, 67, 71, 78, 79, 80, 81, 82, 84, 86, 88, 89, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [8, 62], ⟨126, true, (203793/1000000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (73541/125000)⟩⟩, ⟨.polynomial 44, [8], ⟨145, false, (280539/500000)⟩⟩, ⟨.polynomial 101, [7], ⟨345, false, (133563/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 32, 105, 59, 49, 48, 91], ⟨478, true, (21067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [83, 33, 106, 60, 103, 13, 87], ⟨179, true, (67773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [83, 40, 103, 64, 82, 79], ⟨69, false, (65493/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [84, 41, 104, 65, 22, 59, 94], ⟨456, true, (13557/62500)⟩⟩]
def state59 : List Endpoint := [⟨456, true, (13557/62500)⟩, ⟨69, false, (65493/100000)⟩, ⟨179, true, (67773/500000)⟩, ⟨478, true, (21067/200000)⟩, ⟨345, false, (133563/250000)⟩, ⟨145, false, (280539/500000)⟩, ⟨134, false, (73541/125000)⟩, ⟨126, true, (203793/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 42, 105, 66, 50, 59, 51], ⟨146, true, (200071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 43, 106, 67, 42, 59, 4], ⟨467, true, (40693/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 44, 107, 68, 24, 21, 93], ⟨469, true, (230773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [87, 101, 47, 66, 65, 58, 50], ⟨357, true, (96943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [88, 102, 48, 67, 44, 106, 100], ⟨367, true, (102831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [89, 103, 49, 68, 66, 104, 74], ⟨567, true, (36621/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [89, 74, 115, 47, 88, 101], ⟨578, false, (105883/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, false⟩, [8, 78, 51, 72, 119, 109, 61], ⟨237, true, (106189/1000000)⟩⟩]
def state60 : List Endpoint := [⟨237, true, (106189/1000000)⟩, ⟨578, false, (105883/200000)⟩, ⟨567, true, (36621/250000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨357, true, (96943/500000)⟩, ⟨469, true, (230773/1000000)⟩, ⟨467, true, (40693/250000)⟩, ⟨146, true, (200071/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [88, 8, 107, 108, 106, 54, 97], ⟨679, true, (104733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [29, 8, 16, 109, 88, 84], ⟨169, false, (128187/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [83, 8, 77, 110, 111, 107, 67], ⟨368, true, (133341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [84, 9, 78, 111, 59, 105, 100], ⟨569, true, (27479/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [30, 9, 49, 112, 123, 62, 118], ⟨16, true, (26633/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [92, 15, 111, 47, 92], ⟨127, false, (86759/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [93, 16, 112, 48, 74, 25, 108], ⟨457, true, (21541/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [94, 17, 113, 49, 34, 25], ⟨479, true, (36771/200000)⟩⟩]
def state61 : List Endpoint := [⟨479, true, (36771/200000)⟩, ⟨457, true, (21541/100000)⟩, ⟨127, false, (86759/250000)⟩, ⟨16, true, (26633/250000)⟩, ⟨569, true, (27479/250000)⟩, ⟨368, true, (133341/1000000)⟩, ⟨169, false, (128187/250000)⟩, ⟨679, true, (104733/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨479, true, (36771/200000)⟩, ⟨457, true, (21541/100000)⟩, ⟨127, false, (86759/250000)⟩, ⟨16, true, (26633/250000)⟩, ⟨569, true, (27479/250000)⟩, ⟨368, true, (133341/1000000)⟩, ⟨169, false, (128187/250000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨237, true, (106189/1000000)⟩, ⟨578, false, (105883/200000)⟩, ⟨567, true, (36621/250000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨357, true, (96943/500000)⟩, ⟨469, true, (230773/1000000)⟩, ⟨467, true, (40693/250000)⟩, ⟨146, true, (200071/1000000)⟩, ⟨456, true, (13557/62500)⟩, ⟨179, true, (67773/500000)⟩, ⟨478, true, (21067/200000)⟩, ⟨345, false, (133563/250000)⟩, ⟨145, false, (280539/500000)⟩, ⟨134, false, (73541/125000)⟩, ⟨126, true, (203793/1000000)⟩, ⟨189, true, (2633/6250)⟩, ⟨158, true, (423067/1000000)⟩, ⟨349, false, (720961/1000000)⟩, ⟨289, true, (106741/200000)⟩, ⟨258, true, (400527/1000000)⟩, ⟨58, true, (15709/31250)⟩, ⟨39, true, (420583/1000000)⟩, ⟨34, true, (381327/1000000)⟩, ⟨29, true, (103981/250000)⟩, ⟨27, false, (2349/6250)⟩, ⟨28, true, (398653/1000000)⟩, ⟨26, false, (92253/250000)⟩, ⟨24, true, (207413/500000)⟩, ⟨379, true, (21329/200000)⟩, ⟨689, true, (23333/100000)⟩, ⟨168, true, (11843/100000)⟩, ⟨127, true, (180997/1000000)⟩, ⟨157, true, (53823/500000)⟩, ⟨257, true, (84851/500000)⟩, ⟨269, true, (37361/200000)⟩, ⟨46, true, (129743/1000000)⟩, ⟨136, true, (37213/250000)⟩, ⟨36, true, (30769/200000)⟩, ⟨47, true, (170363/1000000)⟩, ⟨268, true, (11357/100000)⟩, ⟨346, true, (97739/1000000)⟩, ⟨79, true, (53371/500000)⟩, ⟨137, true, (5349/31250)⟩, ⟨178, true, (13013/125000)⟩, ⟨148, true, (7101/50000)⟩, ⟨48, true, (17641/125000)⟩, ⟨18, true, (142643/1000000)⟩, ⟨247, true, (76281/200000)⟩, ⟨56, true, (195399/500000)⟩, ⟨347, false, (119923/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 33, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 65, 67, 69, 72, 74, 77, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [65, 17, 82, 39, 27, 24, 73], ⟨578, true, (218751/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [66, 18, 83, 40, 27, 24], ⟨789, true, (24219/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [23, 17, 46, 50, 23], ⟨136, false, (145259/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [60, 17, 14, 51, 66, 82, 12], ⟨568, false, (422853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [29, 17, 84, 52, 12, 59, 86], ⟨267, true, (16803/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [67, 42, 85, 10, 101, 38, 36], ⟨26, true, (196601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 46, 83, 7, 49, 62, 9], ⟨67, true, (79051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [27, 47, 84, 8, 60, 35, 61], ⟨78, true, (201639/1000000)⟩⟩]
def state62 : List Endpoint := [⟨78, true, (201639/1000000)⟩, ⟨67, true, (79051/500000)⟩, ⟨26, true, (196601/1000000)⟩, ⟨267, true, (16803/125000)⟩, ⟨568, false, (422853/1000000)⟩, ⟨136, false, (145259/500000)⟩, ⟨789, true, (24219/125000)⟩, ⟨578, true, (218751/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [28, 48, 85, 9, 27, 29], ⟨347, false, (466491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [29, 49, 86, 10, 88, 69], ⟨578, false, (65167/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [71, 27, 10, 87, 45, 105, 41], ⟨27, true, (55241/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [72, 28, 11, 88, 41, 105, 40], ⟨37, true, (53457/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [73, 29, 12, 89, 73], ⟨479, false, (86759/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 30, 13, 90, 89, 51, 50], ⟨678, true, (30949/250000)⟩⟩, ⟨.polynomial 107, [8, 57, 98], ⟨24, true, (26209/62500)⟩⟩, ⟨.polynomial 45, [4, 108, 56], ⟨25, true, (241833/500000)⟩⟩]
def state63 : List Endpoint := [⟨25, true, (241833/500000)⟩, ⟨24, true, (26209/62500)⟩, ⟨678, true, (30949/250000)⟩, ⟨479, false, (86759/250000)⟩, ⟨37, true, (53457/250000)⟩, ⟨27, true, (55241/250000)⟩, ⟨578, false, (65167/125000)⟩, ⟨347, false, (466491/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 0, [10, 105, 63], ⟨28, true, (403171/1000000)⟩⟩, ⟨.polynomial 1, [6, 66, 99], ⟨29, true, (210353/500000)⟩⟩, ⟨.polynomial 86, [6, 111, 30], ⟨35, true, (250357/500000)⟩⟩, ⟨.polynomial 46, [64, 108, 24], ⟨38, true, (190093/500000)⟩⟩, ⟨.polynomial 48, [66, 113, 21], ⟨45, true, (478773/1000000)⟩⟩, ⟨.polynomial 50, [114, 14, 31], ⟨56, true, (198793/500000)⟩⟩, ⟨.polynomial 51, [115, 14, 21], ⟨58, true, (51339/100000)⟩⟩, ⟨.polynomial 53, [15, 72, 21], ⟨89, true, (502133/1000000)⟩⟩]
def state64 : List Endpoint := [⟨89, true, (502133/1000000)⟩, ⟨58, true, (51339/100000)⟩, ⟨56, true, (198793/500000)⟩, ⟨45, true, (478773/1000000)⟩, ⟨38, true, (190093/500000)⟩, ⟨35, true, (250357/500000)⟩, ⟨29, true, (210353/500000)⟩, ⟨28, true, (403171/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [108, 107, 40], ⟨245, true, (12591/31250)⟩⟩, ⟨.polynomial 87, [109, 47, 40], ⟨124, true, (15527/31250)⟩⟩, ⟨.polynomial 55, [110, 21, 40], ⟨247, true, (97549/250000)⟩⟩, ⟨.polynomial 56, [111, 69, 40], ⟨249, true, (255289/500000)⟩⟩, ⟨.polynomial 57, [50, 75, 66], ⟨128, true, (435793/1000000)⟩⟩, ⟨.polynomial 2, [68, 111, 46], ⟨129, true, (409543/1000000)⟩⟩, ⟨.polynomial 108, [78, 74, 45], ⟨134, true, (223331/500000)⟩⟩, ⟨.polynomial 59, [79, 42, 45], ⟨347, true, (181671/500000)⟩⟩]
def state65 : List Endpoint := [⟨347, true, (181671/500000)⟩, ⟨134, true, (223331/500000)⟩, ⟨129, true, (409543/1000000)⟩, ⟨128, true, (435793/1000000)⟩, ⟨249, true, (255289/500000)⟩, ⟨247, true, (97549/250000)⟩, ⟨124, true, (15527/31250)⟩, ⟨245, true, (12591/31250)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 60, [80, 112, 45], ⟨349, true, (52689/125000)⟩⟩, ⟨.polynomial 61, [83, 69, 50], ⟨139, true, (413359/1000000)⟩⟩, ⟨.polynomial 62, [45, 39, 20], ⟨378, true, (11249/31250)⟩⟩, ⟨.polynomial 63, [36, 112, 75], ⟨145, true, (52007/125000)⟩⟩, ⟨.polynomial 64, [113, 36, 53], ⟨149, true, (412401/1000000)⟩⟩, ⟨.polynomial 102, [88, 54, 35], ⟨189, true, (216701/500000)⟩⟩, ⟨.polynomial 116, [22, 128, 133, 130, 107], ⟨15, true, (3727/40000)⟩⟩, ⟨.polynomial 89, [134, 31, 22, 130, 71], ⟨18, true, (149657/1000000)⟩⟩]
def state66 : List Endpoint := [⟨18, true, (149657/1000000)⟩, ⟨15, true, (3727/40000)⟩, ⟨189, true, (216701/500000)⟩, ⟨149, true, (412401/1000000)⟩, ⟨145, true, (52007/125000)⟩, ⟨378, true, (11249/31250)⟩, ⟨139, true, (413359/1000000)⟩, ⟨349, true, (52689/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨18, true, (149657/1000000)⟩, ⟨15, true, (3727/40000)⟩, ⟨189, true, (216701/500000)⟩, ⟨149, true, (412401/1000000)⟩, ⟨145, true, (52007/125000)⟩, ⟨378, true, (11249/31250)⟩, ⟨139, true, (413359/1000000)⟩, ⟨349, true, (52689/125000)⟩, ⟨347, true, (181671/500000)⟩, ⟨134, true, (223331/500000)⟩, ⟨129, true, (409543/1000000)⟩, ⟨128, true, (435793/1000000)⟩, ⟨249, true, (255289/500000)⟩, ⟨247, true, (97549/250000)⟩, ⟨124, true, (15527/31250)⟩, ⟨245, true, (12591/31250)⟩, ⟨89, true, (502133/1000000)⟩, ⟨58, true, (51339/100000)⟩, ⟨56, true, (198793/500000)⟩, ⟨45, true, (478773/1000000)⟩, ⟨38, true, (190093/500000)⟩, ⟨35, true, (250357/500000)⟩, ⟨29, true, (210353/500000)⟩, ⟨28, true, (403171/1000000)⟩, ⟨25, true, (241833/500000)⟩, ⟨24, true, (26209/62500)⟩, ⟨479, false, (86759/250000)⟩, ⟨37, true, (53457/250000)⟩, ⟨27, true, (55241/250000)⟩, ⟨578, false, (65167/125000)⟩, ⟨347, false, (466491/1000000)⟩, ⟨78, true, (201639/1000000)⟩, ⟨67, true, (79051/500000)⟩, ⟨26, true, (196601/1000000)⟩, ⟨267, true, (16803/125000)⟩, ⟨568, false, (422853/1000000)⟩, ⟨136, false, (145259/500000)⟩, ⟨457, true, (21541/100000)⟩, ⟨127, false, (86759/250000)⟩, ⟨569, true, (27479/250000)⟩, ⟨368, true, (133341/1000000)⟩, ⟨169, false, (128187/250000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨237, true, (106189/1000000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨357, true, (96943/500000)⟩, ⟨469, true, (230773/1000000)⟩, ⟨467, true, (40693/250000)⟩, ⟨146, true, (200071/1000000)⟩, ⟨456, true, (13557/62500)⟩, ⟨179, true, (67773/500000)⟩, ⟨478, true, (21067/200000)⟩, ⟨345, false, (133563/250000)⟩, ⟨145, false, (280539/500000)⟩, ⟨134, false, (73541/125000)⟩, ⟨289, true, (106741/200000)⟩, ⟨34, true, (381327/1000000)⟩, ⟨26, false, (92253/250000)⟩, ⟨379, true, (21329/200000)⟩, ⟨689, true, (23333/100000)⟩, ⟨47, true, (170363/1000000)⟩, ⟨148, true, (7101/50000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 42, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 66, 70, 74, 76, 77, 86, 92, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 135, 136] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [97, 86, 24, 89, 57], ⟨235, true, (145333/1000000)⟩⟩, ⟨.polynomial 109, [91, 84, 90, 7, 37], ⟨239, true, (81047/500000)⟩⟩, ⟨.polynomial 110, [58, 84, 21, 86, 54], ⟨48, true, (74861/500000)⟩⟩, ⟨.polynomial 111, [94, 64, 17, 87, 57], ⟨248, true, (100991/1000000)⟩⟩, ⟨.polynomial 4, [13, 86, 88, 8, 56], ⟨148, true, (150177/1000000)⟩⟩, ⟨.polynomial 117, [87, 8, 86, 0, 58], ⟨489, true, (1457/15625)⟩⟩, ⟨.polynomial 118, [25, 84, 7, 87, 59], ⟨59, true, (94801/1000000)⟩⟩, ⟨.polynomial 5, [103, 87, 101, 21, 45], ⟨14, true, (158073/1000000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (158073/1000000)⟩, ⟨59, true, (94801/1000000)⟩, ⟨489, true, (1457/15625)⟩, ⟨148, true, (150177/1000000)⟩, ⟨248, true, (100991/1000000)⟩, ⟨48, true, (74861/500000)⟩, ⟨239, true, (81047/500000)⟩, ⟨235, true, (145333/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 119, [17, 58, 14, 88, 72], ⟨137, true, (85987/500000)⟩⟩, ⟨.polynomial 120, [27, 88, 101, 58, 44], ⟨46, true, (135149/1000000)⟩⟩, ⟨.polynomial 104, [1, 61, 15, 90, 40], ⟨178, true, (22119/200000)⟩⟩, ⟨.polynomial 69, [23, 88, 96, 92, 37], ⟨259, true, (161749/1000000)⟩⟩, ⟨.polynomial 112, [97, 14, 67, 62, 80], ⟨789, true, (195711/1000000)⟩⟩, ⟨.polynomial 92, [20, 90, 71, 94, 39], ⟨359, true, (141537/1000000)⟩⟩, ⟨.polynomial 7, [27, 7, 99, 33, 26, 109, 88], ⟨479, true, (186957/1000000)⟩⟩, ⟨.polynomial 9, [24, 110, 95, 36, 23, 16, 86], ⟨137, true, (88377/500000)⟩⟩]
def state68 : List Endpoint := [⟨137, true, (88377/500000)⟩, ⟨479, true, (186957/1000000)⟩, ⟨359, true, (141537/1000000)⟩, ⟨789, true, (195711/1000000)⟩, ⟨259, true, (161749/1000000)⟩, ⟨178, true, (22119/200000)⟩, ⟨46, true, (135149/1000000)⟩, ⟨137, true, (85987/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 93, [94, 76, 19, 111, 97, 110, 69], ⟨79, true, (112009/1000000)⟩⟩, ⟨.polynomial 105, [108, 109, 104, 37, 106, 14, 90], ⟨346, true, (50323/500000)⟩⟩, ⟨.polynomial 94, [69, 107, 23, 105, 102, 52, 48], ⟨268, true, (59781/500000)⟩⟩, ⟨.polynomial 17, [11, 104, 99, 41, 113, 31, 87], ⟨47, true, (176013/1000000)⟩⟩, ⟨.polynomial 121, [115, 75, 51, 8, 37, 105, 92], ⟨578, true, (225849/1000000)⟩⟩, ⟨.polynomial 71, [44, 104, 37, 110, 43, 61, 88], ⟨36, true, (80029/500000)⟩⟩, ⟨.polynomial 106, [33, 105, 24, 111, 32, 62, 89], ⟨136, true, (154529/1000000)⟩⟩, ⟨.polynomial 73, [50, 18, 28, 15, 43, 103, 77], ⟨78, true, (52849/250000)⟩⟩]
def state69 : List Endpoint := [⟨78, true, (52849/250000)⟩, ⟨136, true, (154529/1000000)⟩, ⟨36, true, (80029/500000)⟩, ⟨578, true, (225849/1000000)⟩, ⟨47, true, (176013/1000000)⟩, ⟨268, true, (59781/500000)⟩, ⟨346, true, (50323/500000)⟩, ⟨79, true, (112009/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 122, [113, 104, 68, 38, 67, 72, 78], ⟨267, true, (17207/125000)⟩⟩, ⟨.polynomial 95, [114, 28, 108, 39, 23, 73, 79], ⟨269, true, (99427/500000)⟩⟩, ⟨.polynomial 22, [103, 40, 111, 30, 14, 106, 90], ⟨257, true, (4341/25000)⟩⟩, ⟨.polynomial 74, [123, 104, 37, 122, 120, 0, 99], ⟨157, true, (54627/500000)⟩⟩, ⟨.polynomial 113, [53, 0, 43, 122, 52, 108, 99], ⟨127, true, (185893/1000000)⟩⟩, ⟨.polynomial 75, [44, 121, 48, 10, 53, 108, 104], ⟨568, true, (25307/125000)⟩⟩, ⟨.polynomial 77, [126, 89, 40, 122, 123, 11, 102], ⟨168, true, (12319/100000)⟩⟩, ⟨.polynomial 123, [111, 71, 15, 110, 39, 0, 85], ⟨678, true, (62549/500000)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (62549/500000)⟩, ⟨168, true, (12319/100000)⟩, ⟨568, true, (25307/125000)⟩, ⟨127, true, (185893/1000000)⟩, ⟨157, true, (54627/500000)⟩, ⟨257, true, (4341/25000)⟩, ⟨269, true, (99427/500000)⟩, ⟨267, true, (17207/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨678, true, (62549/500000)⟩, ⟨168, true, (12319/100000)⟩, ⟨568, true, (25307/125000)⟩, ⟨127, true, (185893/1000000)⟩, ⟨157, true, (54627/500000)⟩, ⟨257, true, (4341/25000)⟩, ⟨269, true, (99427/500000)⟩, ⟨267, true, (17207/125000)⟩, ⟨78, true, (52849/250000)⟩, ⟨136, true, (154529/1000000)⟩, ⟨36, true, (80029/500000)⟩, ⟨578, true, (225849/1000000)⟩, ⟨47, true, (176013/1000000)⟩, ⟨268, true, (59781/500000)⟩, ⟨346, true, (50323/500000)⟩, ⟨79, true, (112009/1000000)⟩, ⟨137, true, (88377/500000)⟩, ⟨479, true, (186957/1000000)⟩, ⟨359, true, (141537/1000000)⟩, ⟨789, true, (195711/1000000)⟩, ⟨178, true, (22119/200000)⟩, ⟨46, true, (135149/1000000)⟩, ⟨14, true, (158073/1000000)⟩, ⟨59, true, (94801/1000000)⟩, ⟨489, true, (1457/15625)⟩, ⟨148, true, (150177/1000000)⟩, ⟨248, true, (100991/1000000)⟩, ⟨48, true, (74861/500000)⟩, ⟨239, true, (81047/500000)⟩, ⟨235, true, (145333/1000000)⟩, ⟨18, true, (149657/1000000)⟩, ⟨15, true, (3727/40000)⟩, ⟨149, true, (412401/1000000)⟩, ⟨139, true, (413359/1000000)⟩, ⟨349, true, (52689/125000)⟩, ⟨124, true, (15527/31250)⟩, ⟨245, true, (12591/31250)⟩, ⟨56, true, (198793/500000)⟩, ⟨38, true, (190093/500000)⟩, ⟨35, true, (250357/500000)⟩, ⟨479, false, (86759/250000)⟩, ⟨27, true, (55241/250000)⟩, ⟨578, false, (65167/125000)⟩, ⟨347, false, (466491/1000000)⟩, ⟨67, true, (79051/500000)⟩, ⟨26, true, (196601/1000000)⟩, ⟨457, true, (21541/100000)⟩, ⟨569, true, (27479/250000)⟩, ⟨368, true, (133341/1000000)⟩, ⟨169, false, (128187/250000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨357, true, (96943/500000)⟩, ⟨469, true, (230773/1000000)⟩, ⟨467, true, (40693/250000)⟩, ⟨146, true, (200071/1000000)⟩, ⟨179, true, (67773/500000)⟩, ⟨145, false, (280539/500000)⟩, ⟨134, false, (73541/125000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 46, 47, 50, 52, 53, 58, 60, 61, 62, 64, 65, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 85, 86, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 78, [32, 48, 33, 75, 34, 1, 58], ⟨689, true, (24707/100000)⟩⟩, ⟨.polynomial 96, [93, 20, 85, 16, 39, 82, 71], ⟨379, true, (27787/250000)⟩⟩, ⟨.polynomial 80, [47, 23, 85], ⟨24, true, (1699/4000)⟩⟩, ⟨.polynomial 124, [44, 93, 8], ⟨25, true, (121901/250000)⟩⟩, ⟨.polynomial 97, [74, 91, 17], ⟨26, false, (18151/50000)⟩⟩, ⟨.polynomial 97, [50, 92, 18], ⟨28, true, (409163/1000000)⟩⟩, ⟨.polynomial 26, [75, 21, 87], ⟨27, false, (370573/1000000)⟩⟩, ⟨.polynomial 26, [48, 22, 88], ⟨29, true, (425973/1000000)⟩⟩]
def state71 : List Endpoint := [⟨29, true, (425973/1000000)⟩, ⟨27, false, (370573/1000000)⟩, ⟨28, true, (409163/1000000)⟩, ⟨26, false, (18151/50000)⟩, ⟨25, true, (121901/250000)⟩, ⟨24, true, (1699/4000)⟩, ⟨379, true, (27787/250000)⟩, ⟨689, true, (24707/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 81, [18, 29, 22], ⟨34, true, (395853/1000000)⟩⟩, ⟨.polynomial 28, [21, 99, 55], ⟨45, true, (484423/1000000)⟩⟩, ⟨.polynomial 29, [22, 25, 27], ⟨49, true, (474979/1000000)⟩⟩, ⟨.polynomial 83, [101, 19, 22], ⟨58, true, (106049/200000)⟩⟩, ⟨.polynomial 125, [95, 19, 66], ⟨247, true, (98357/250000)⟩⟩, ⟨.polynomial 32, [96, 19, 66], ⟨249, true, (522627/1000000)⟩⟩, ⟨.polynomial 114, [74, 95, 54], ⟨249, false, (212759/250000)⟩⟩, ⟨.polynomial 33, [97, 28, 17], ⟨258, true, (207509/500000)⟩⟩]
def state72 : List Endpoint := [⟨258, true, (207509/500000)⟩, ⟨249, false, (212759/250000)⟩, ⟨249, true, (522627/1000000)⟩, ⟨247, true, (98357/250000)⟩, ⟨58, true, (106049/200000)⟩, ⟨49, true, (474979/1000000)⟩, ⟨45, true, (484423/1000000)⟩, ⟨34, true, (395853/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 35, [19, 97, 72], ⟨129, true, (414439/1000000)⟩⟩, ⟨.polynomial 36, [30, 23, 16], ⟨289, true, (282743/500000)⟩⟩, ⟨.polynomial 115, [32, 27, 73], ⟨134, true, (227623/500000)⟩⟩, ⟨.polynomial 98, [62, 17, 59], ⟨349, false, (702379/1000000)⟩⟩, ⟨.polynomial 99, [72, 36, 24], ⟨135, true, (239947/500000)⟩⟩, ⟨.polynomial 126, [72, 69, 21], ⟨378, true, (36127/100000)⟩⟩, ⟨.polynomial 38, [68, 98, 26], ⟨145, true, (6526/15625)⟩⟩, ⟨.polynomial 38, [80, 99, 27], ⟨457, false, (44853/125000)⟩⟩]
def state73 : List Endpoint := [⟨457, false, (44853/125000)⟩, ⟨145, true, (6526/15625)⟩, ⟨378, true, (36127/100000)⟩, ⟨135, true, (239947/500000)⟩, ⟨349, false, (702379/1000000)⟩, ⟨134, true, (227623/500000)⟩, ⟨289, true, (282743/500000)⟩, ⟨129, true, (414439/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 39, [100, 41, 80], ⟨149, true, (415503/1000000)⟩⟩, ⟨.polynomial 40, [29, 36, 45], ⟨158, true, (222849/500000)⟩⟩, ⟨.polynomial 41, [46, 82, 45], ⟨189, true, (110463/250000)⟩⟩, ⟨.polynomial 43, [10, 76], ⟨126, true, (206713/1000000)⟩⟩, ⟨.polynomial 127, [59], ⟨13, true, (3727/40000)⟩⟩, ⟨.polynomial 44, [6], ⟨134, false, (9099/15625)⟩⟩, ⟨.polynomial 44, [11], ⟨145, false, (272377/500000)⟩⟩, ⟨.polynomial 101, [10], ⟨345, false, (260053/500000)⟩⟩]
def state74 : List Endpoint := [⟨345, false, (260053/500000)⟩, ⟨145, false, (272377/500000)⟩, ⟨134, false, (9099/15625)⟩, ⟨13, true, (3727/40000)⟩, ⟨126, true, (206713/1000000)⟩, ⟨189, true, (110463/250000)⟩, ⟨158, true, (222849/500000)⟩, ⟨149, true, (415503/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [103, 37, 122, 73, 59, 58, 110], ⟨478, true, (108351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [103, 46, 120, 78, 102, 100], ⟨69, false, (322903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [104, 47, 121, 79, 24, 70, 112], ⟨456, true, (112191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [105, 48, 122, 80, 57, 70, 60], ⟨146, true, (207833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [106, 49, 123, 81, 48, 23, 3], ⟨467, true, (168467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [107, 50, 124, 82, 26, 23, 61], ⟨469, true, (241919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [108, 51, 125, 83, 127, 41, 58], ⟨167, true, (114019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [108, 120, 54, 80, 78, 68, 57], ⟨357, true, (200309/1000000)⟩⟩]
def state75 : List Endpoint := [⟨357, true, (200309/1000000)⟩, ⟨167, true, (114019/1000000)⟩, ⟨469, true, (241919/1000000)⟩, ⟨467, true, (168467/1000000)⟩, ⟨146, true, (207833/1000000)⟩, ⟨456, true, (112191/500000)⟩, ⟨69, false, (322903/500000)⟩, ⟨478, true, (108351/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨357, true, (200309/1000000)⟩, ⟨167, true, (114019/1000000)⟩, ⟨469, true, (241919/1000000)⟩, ⟨467, true, (168467/1000000)⟩, ⟨146, true, (207833/1000000)⟩, ⟨456, true, (112191/500000)⟩, ⟨69, false, (322903/500000)⟩, ⟨478, true, (108351/1000000)⟩, ⟨345, false, (260053/500000)⟩, ⟨145, false, (272377/500000)⟩, ⟨134, false, (9099/15625)⟩, ⟨13, true, (3727/40000)⟩, ⟨126, true, (206713/1000000)⟩, ⟨189, true, (110463/250000)⟩, ⟨158, true, (222849/500000)⟩, ⟨149, true, (415503/1000000)⟩, ⟨457, false, (44853/125000)⟩, ⟨145, true, (6526/15625)⟩, ⟨378, true, (36127/100000)⟩, ⟨349, false, (702379/1000000)⟩, ⟨289, true, (282743/500000)⟩, ⟨258, true, (207509/500000)⟩, ⟨249, false, (212759/250000)⟩, ⟨249, true, (522627/1000000)⟩, ⟨247, true, (98357/250000)⟩, ⟨58, true, (106049/200000)⟩, ⟨45, true, (484423/1000000)⟩, ⟨34, true, (395853/1000000)⟩, ⟨29, true, (425973/1000000)⟩, ⟨27, false, (370573/1000000)⟩, ⟨28, true, (409163/1000000)⟩, ⟨26, false, (18151/50000)⟩, ⟨25, true, (121901/250000)⟩, ⟨24, true, (1699/4000)⟩, ⟨379, true, (27787/250000)⟩, ⟨689, true, (24707/100000)⟩, ⟨168, true, (12319/100000)⟩, ⟨127, true, (185893/1000000)⟩, ⟨157, true, (54627/500000)⟩, ⟨257, true, (4341/25000)⟩, ⟨269, true, (99427/500000)⟩, ⟨267, true, (17207/125000)⟩, ⟨136, true, (154529/1000000)⟩, ⟨36, true, (80029/500000)⟩, ⟨47, true, (176013/1000000)⟩, ⟨268, true, (59781/500000)⟩, ⟨346, true, (50323/500000)⟩, ⟨79, true, (112009/1000000)⟩, ⟨137, true, (88377/500000)⟩, ⟨479, true, (186957/1000000)⟩, ⟨178, true, (22119/200000)⟩, ⟨46, true, (135149/1000000)⟩, ⟨14, true, (158073/1000000)⟩, ⟨59, true, (94801/1000000)⟩, ⟨148, true, (150177/1000000)⟩, ⟨48, true, (74861/500000)⟩, ⟨239, true, (81047/500000)⟩, ⟨18, true, (149657/1000000)⟩, ⟨245, true, (12591/31250)⟩, ⟨56, true, (198793/500000)⟩, ⟨35, true, (250357/500000)⟩, ⟨27, true, (55241/250000)⟩, ⟨578, false, (65167/125000)⟩, ⟨347, false, (466491/1000000)⟩, ⟨67, true, (79051/500000)⟩, ⟨569, true, (27479/250000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 65, 67, 68, 70, 76, 77, 79, 81, 82, 83, 84, 87, 90, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [77, 89, 47, 61, 43, 93, 87], ⟨367, true, (51917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [78, 90, 48, 62, 27, 59, 86], ⟨457, true, (216553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [79, 91, 49, 63, 61, 92, 67], ⟨567, true, (148707/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 1, 101, 47, 99, 18, 85], ⟨179, true, (136467/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, false⟩, [10, 70, 51, 68, 104, 97, 60], ⟨237, true, (21983/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [79, 10, 95, 96, 94, 54, 86], ⟨679, true, (105663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [74, 9, 47, 97, 98, 94, 24], ⟨368, true, (13479/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [29, 9, 47, 98, 106, 59, 103], ⟨16, true, (21641/200000)⟩⟩]
def state76 : List Endpoint := [⟨16, true, (21641/200000)⟩, ⟨368, true, (13479/100000)⟩, ⟨679, true, (105663/1000000)⟩, ⟨237, true, (21983/200000)⟩, ⟨179, true, (136467/1000000)⟩, ⟨567, true, (148707/1000000)⟩, ⟨457, true, (216553/1000000)⟩, ⟨367, true, (51917/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [81, 4, 97, 45, 81], ⟨127, false, (69223/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [82, 5, 98, 46, 67, 26, 94], ⟨457, true, (27367/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [83, 6, 99, 47, 33, 25], ⟨479, true, (95523/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [84, 7, 100, 48, 32, 25, 91], ⟨578, true, (45267/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [85, 8, 101, 49, 32, 25], ⟨789, true, (41093/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [23, 17, 55, 59, 23], ⟨136, false, (273857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [77, 17, 13, 60, 22, 30], ⟨456, false, (184771/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [78, 18, 14, 61, 86, 101, 77], ⟨568, false, (207531/500000)⟩⟩]
def state77 : List Endpoint := [⟨568, false, (207531/500000)⟩, ⟨456, false, (184771/500000)⟩, ⟨136, false, (273857/1000000)⟩, ⟨789, true, (41093/200000)⟩, ⟨578, true, (45267/200000)⟩, ⟨479, true, (95523/500000)⟩, ⟨457, true, (27367/125000)⟩, ⟨127, false, (69223/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [35, 18, 103, 62, 11, 40, 105], ⟨267, true, (34651/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [87, 52, 104, 10, 117, 47, 45], ⟨26, true, (100329/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [27, 56, 102, 8, 51, 50, 117], ⟨27, true, (226901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [28, 57, 103, 9, 46, 79, 30], ⟨37, true, (223453/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 58, 104, 10, 71, 79, 12], ⟨67, true, (163011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [30, 59, 105, 11, 76, 46, 78], ⟨78, true, (214643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 60, 106, 12, 30, 32], ⟨347, false, (454921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [32, 61, 107, 13, 108, 92], ⟨479, false, (173003/500000)⟩⟩]
def state78 : List Endpoint := [⟨479, false, (173003/500000)⟩, ⟨347, false, (454921/1000000)⟩, ⟨78, true, (214643/1000000)⟩, ⟨67, true, (163011/1000000)⟩, ⟨37, true, (223453/1000000)⟩, ⟨27, true, (226901/1000000)⟩, ⟨26, true, (100329/500000)⟩, ⟨267, true, (34651/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨479, false, (173003/500000)⟩, ⟨347, false, (454921/1000000)⟩, ⟨78, true, (214643/1000000)⟩, ⟨67, true, (163011/1000000)⟩, ⟨37, true, (223453/1000000)⟩, ⟨27, true, (226901/1000000)⟩, ⟨26, true, (100329/500000)⟩, ⟨267, true, (34651/250000)⟩, ⟨568, false, (207531/500000)⟩, ⟨456, false, (184771/500000)⟩, ⟨136, false, (273857/1000000)⟩, ⟨789, true, (41093/200000)⟩, ⟨578, true, (45267/200000)⟩, ⟨479, true, (95523/500000)⟩, ⟨457, true, (27367/125000)⟩, ⟨127, false, (69223/200000)⟩, ⟨368, true, (13479/100000)⟩, ⟨679, true, (105663/1000000)⟩, ⟨237, true, (21983/200000)⟩, ⟨179, true, (136467/1000000)⟩, ⟨567, true, (148707/1000000)⟩, ⟨367, true, (51917/500000)⟩, ⟨357, true, (200309/1000000)⟩, ⟨167, true, (114019/1000000)⟩, ⟨469, true, (241919/1000000)⟩, ⟨467, true, (168467/1000000)⟩, ⟨146, true, (207833/1000000)⟩, ⟨456, true, (112191/500000)⟩, ⟨478, true, (108351/1000000)⟩, ⟨345, false, (260053/500000)⟩, ⟨145, false, (272377/500000)⟩, ⟨134, false, (9099/15625)⟩, ⟨126, true, (206713/1000000)⟩, ⟨289, true, (282743/500000)⟩, ⟨34, true, (395853/1000000)⟩, ⟨27, false, (370573/1000000)⟩, ⟨26, false, (18151/50000)⟩, ⟨379, true, (27787/250000)⟩, ⟨689, true, (24707/100000)⟩, ⟨168, true, (12319/100000)⟩, ⟨127, true, (185893/1000000)⟩, ⟨157, true, (54627/500000)⟩, ⟨257, true, (4341/25000)⟩, ⟨269, true, (99427/500000)⟩, ⟨136, true, (154529/1000000)⟩, ⟨36, true, (80029/500000)⟩, ⟨47, true, (176013/1000000)⟩, ⟨268, true, (59781/500000)⟩, ⟨346, true, (50323/500000)⟩, ⟨79, true, (112009/1000000)⟩, ⟨137, true, (88377/500000)⟩, ⟨178, true, (22119/200000)⟩, ⟨46, true, (135149/1000000)⟩, ⟨59, true, (94801/1000000)⟩, ⟨148, true, (150177/1000000)⟩, ⟨239, true, (81047/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 80, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 19, 13, 70, 69, 39, 38], ⟨678, true, (63957/500000)⟩⟩, ⟨.polynomial 107, [7, 53, 78], ⟨24, true, (428807/1000000)⟩⟩, ⟨.polynomial 45, [7, 86, 44], ⟨25, true, (493541/1000000)⟩⟩, ⟨.polynomial 0, [9, 84, 50], ⟨28, true, (20661/50000)⟩⟩, ⟨.polynomial 1, [9, 53, 79], ⟨29, true, (43191/100000)⟩⟩, ⟨.polynomial 86, [9, 89, 27], ⟨35, true, (258381/500000)⟩⟩, ⟨.polynomial 46, [51, 87, 22], ⟨38, true, (48481/125000)⟩⟩, ⟨.polynomial 48, [53, 91, 21], ⟨45, true, (487949/1000000)⟩⟩]
def state79 : List Endpoint := [⟨45, true, (487949/1000000)⟩, ⟨38, true, (48481/125000)⟩, ⟨35, true, (258381/500000)⟩, ⟨29, true, (43191/100000)⟩, ⟨28, true, (20661/50000)⟩, ⟨25, true, (493541/1000000)⟩, ⟨24, true, (428807/1000000)⟩, ⟨678, true, (63957/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 50, [92, 11, 28], ⟨56, true, (202359/500000)⟩⟩, ⟨.polynomial 51, [93, 11, 21], ⟨58, true, (266989/500000)⟩⟩, ⟨.polynomial 53, [12, 59, 21], ⟨89, true, (532117/1000000)⟩⟩, ⟨.polynomial 54, [88, 87, 38], ⟨245, true, (205191/500000)⟩⟩, ⟨.polynomial 87, [89, 44, 38], ⟨124, true, (253773/500000)⟩⟩, ⟨.polynomial 55, [90, 20, 38], ⟨247, true, (400071/1000000)⟩⟩, ⟨.polynomial 56, [91, 57, 38], ⟨249, true, (533773/1000000)⟩⟩, ⟨.polynomial 57, [47, 62, 54], ⟨128, true, (89893/200000)⟩⟩]
def state80 : List Endpoint := [⟨128, true, (89893/200000)⟩, ⟨249, true, (533773/1000000)⟩, ⟨247, true, (400071/1000000)⟩, ⟨124, true, (253773/500000)⟩, ⟨245, true, (205191/500000)⟩, ⟨89, true, (532117/1000000)⟩, ⟨58, true, (266989/500000)⟩, ⟨56, true, (202359/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 2, [56, 91, 35], ⟨129, true, (1298/3125)⟩⟩, ⟨.polynomial 108, [65, 61, 43], ⟨134, true, (14469/31250)⟩⟩, ⟨.polynomial 59, [66, 39, 43], ⟨347, true, (372947/1000000)⟩⟩, ⟨.polynomial 59, [20, 40, 44], ⟨346, false, (9131/50000)⟩⟩, ⟨.polynomial 60, [68, 93, 44], ⟨349, true, (87113/200000)⟩⟩, ⟨.polynomial 61, [71, 58, 40], ⟨139, true, (424369/1000000)⟩⟩, ⟨.polynomial 62, [43, 38, 21], ⟨378, true, (183269/500000)⟩⟩, ⟨.polynomial 63, [37, 93, 64], ⟨145, true, (42119/100000)⟩⟩]
def state81 : List Endpoint := [⟨145, true, (42119/100000)⟩, ⟨378, true, (183269/500000)⟩, ⟨139, true, (424369/1000000)⟩, ⟨349, true, (87113/200000)⟩, ⟨346, false, (9131/50000)⟩, ⟨347, true, (372947/1000000)⟩, ⟨134, true, (14469/31250)⟩, ⟨129, true, (1298/3125)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 64, [94, 37, 43], ⟨149, true, (420513/1000000)⟩⟩, ⟨.polynomial 65, [48, 44, 42], ⟨169, true, (356149/1000000)⟩⟩, ⟨.polynomial 102, [77, 45, 37], ⟨189, true, (452527/1000000)⟩⟩, ⟨.polynomial 116, [24, 109, 112, 80, 91], ⟨15, true, (95061/1000000)⟩⟩, ⟨.polynomial 89, [113, 30, 24, 111, 63], ⟨18, true, (15757/100000)⟩⟩, ⟨.polynomial 66, [115, 105, 26, 108, 65], ⟨235, true, (75131/500000)⟩⟩, ⟨.polynomial 128, [116, 13, 115, 85, 94], ⟨123, true, (46651/500000)⟩⟩, ⟨.polynomial 109, [0, 104, 110, 9, 41], ⟨239, true, (175797/1000000)⟩⟩]
def state82 : List Endpoint := [⟨239, true, (175797/1000000)⟩, ⟨123, true, (46651/500000)⟩, ⟨235, true, (75131/500000)⟩, ⟨18, true, (15757/100000)⟩, ⟨15, true, (95061/1000000)⟩, ⟨189, true, (452527/1000000)⟩, ⟨169, true, (356149/1000000)⟩, ⟨149, true, (420513/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 110, [66, 104, 24, 106, 61], ⟨48, true, (9877/62500)⟩⟩, ⟨.polynomial 111, [113, 87, 20, 107, 64], ⟨248, true, (105039/1000000)⟩⟩, ⟨.polynomial 129, [10, 103, 106, 60, 43], ⟨148, true, (158301/1000000)⟩⟩, ⟨.polynomial 117, [107, 10, 106, 0, 65], ⟨489, true, (49407/500000)⟩⟩, ⟨.polynomial 118, [28, 104, 8, 107, 66], ⟨59, true, (99531/1000000)⟩⟩, ⟨.polynomial 5, [122, 107, 120, 24, 52], ⟨14, true, (40341/250000)⟩⟩, ⟨.polynomial 119, [20, 57, 16, 108, 96], ⟨137, true, (22293/125000)⟩⟩, ⟨.polynomial 120, [30, 108, 120, 66, 47], ⟨46, true, (140957/1000000)⟩⟩]
def state83 : List Endpoint := [⟨46, true, (140957/1000000)⟩, ⟨137, true, (22293/125000)⟩, ⟨14, true, (40341/250000)⟩, ⟨59, true, (99531/1000000)⟩, ⟨489, true, (49407/500000)⟩, ⟨148, true, (158301/1000000)⟩, ⟨248, true, (105039/1000000)⟩, ⟨48, true, (9877/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨46, true, (140957/1000000)⟩, ⟨137, true, (22293/125000)⟩, ⟨14, true, (40341/250000)⟩, ⟨59, true, (99531/1000000)⟩, ⟨489, true, (49407/500000)⟩, ⟨148, true, (158301/1000000)⟩, ⟨248, true, (105039/1000000)⟩, ⟨48, true, (9877/62500)⟩, ⟨239, true, (175797/1000000)⟩, ⟨123, true, (46651/500000)⟩, ⟨235, true, (75131/500000)⟩, ⟨18, true, (15757/100000)⟩, ⟨15, true, (95061/1000000)⟩, ⟨189, true, (452527/1000000)⟩, ⟨169, true, (356149/1000000)⟩, ⟨149, true, (420513/1000000)⟩, ⟨145, true, (42119/100000)⟩, ⟨378, true, (183269/500000)⟩, ⟨139, true, (424369/1000000)⟩, ⟨349, true, (87113/200000)⟩, ⟨346, false, (9131/50000)⟩, ⟨347, true, (372947/1000000)⟩, ⟨134, true, (14469/31250)⟩, ⟨129, true, (1298/3125)⟩, ⟨128, true, (89893/200000)⟩, ⟨249, true, (533773/1000000)⟩, ⟨247, true, (400071/1000000)⟩, ⟨124, true, (253773/500000)⟩, ⟨245, true, (205191/500000)⟩, ⟨89, true, (532117/1000000)⟩, ⟨58, true, (266989/500000)⟩, ⟨56, true, (202359/500000)⟩, ⟨45, true, (487949/1000000)⟩, ⟨38, true, (48481/125000)⟩, ⟨35, true, (258381/500000)⟩, ⟨29, true, (43191/100000)⟩, ⟨28, true, (20661/50000)⟩, ⟨25, true, (493541/1000000)⟩, ⟨24, true, (428807/1000000)⟩, ⟨479, false, (173003/500000)⟩, ⟨347, false, (454921/1000000)⟩, ⟨78, true, (214643/1000000)⟩, ⟨27, true, (226901/1000000)⟩, ⟨26, true, (100329/500000)⟩, ⟨457, true, (27367/125000)⟩, ⟨368, true, (13479/100000)⟩, ⟨237, true, (21983/200000)⟩, ⟨179, true, (136467/1000000)⟩, ⟨367, true, (51917/500000)⟩, ⟨357, true, (200309/1000000)⟩, ⟨469, true, (241919/1000000)⟩, ⟨467, true, (168467/1000000)⟩, ⟨146, true, (207833/1000000)⟩, ⟨478, true, (108351/1000000)⟩, ⟨145, false, (272377/500000)⟩, ⟨134, false, (9099/15625)⟩, ⟨289, true, (282743/500000)⟩, ⟨379, true, (27787/250000)⟩, ⟨689, true, (24707/100000)⟩, ⟨47, true, (176013/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 54, 56, 58, 59, 61, 62, 64, 65, 66, 68, 70, 71, 73, 77, 78, 86, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 130, [83, 51, 81, 48, 20], ⟨267, true, (13867/100000)⟩⟩, ⟨.polynomial 104, [2, 54, 18, 75, 41], ⟨178, true, (3669/31250)⟩⟩, ⟨.polynomial 69, [27, 73, 81, 77, 41], ⟨259, true, (10529/62500)⟩⟩, ⟨.polynomial 112, [82, 16, 59, 50, 68], ⟨789, true, (20719/100000)⟩⟩, ⟨.polynomial 92, [23, 75, 61, 79, 43], ⟨359, true, (73473/500000)⟩⟩, ⟨.polynomial 7, [31, 8, 84, 37, 30, 93, 75], ⟨479, true, (195419/1000000)⟩⟩, ⟨.polynomial 9, [28, 94, 80, 40, 27, 18, 73], ⟨137, true, (45859/250000)⟩⟩, ⟨.polynomial 93, [79, 66, 22, 95, 82, 94, 61], ⟨79, true, (23543/200000)⟩⟩]
def state84 : List Endpoint := [⟨79, true, (23543/200000)⟩, ⟨137, true, (45859/250000)⟩, ⟨479, true, (195419/1000000)⟩, ⟨359, true, (73473/500000)⟩, ⟨789, true, (20719/100000)⟩, ⟨259, true, (10529/62500)⟩, ⟨178, true, (3669/31250)⟩, ⟨267, true, (13867/100000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 105, [92, 93, 89, 41, 91, 15, 77], ⟨346, true, (103227/1000000)⟩⟩, ⟨.polynomial 94, [62, 92, 26, 90, 87, 8, 49], ⟨268, true, (12543/100000)⟩⟩, ⟨.polynomial 17, [12, 89, 84, 45, 97, 35, 75], ⟨47, true, (182103/1000000)⟩⟩, ⟨.polynomial 121, [99, 67, 52, 8, 41, 90, 79], ⟨578, true, (240469/1000000)⟩⟩, ⟨.polynomial 71, [48, 89, 41, 95, 47, 57, 76], ⟨36, true, (6669/40000)⟩⟩, ⟨.polynomial 106, [37, 90, 26, 96, 36, 58, 77], ⟨136, true, (7979/50000)⟩⟩, ⟨.polynomial 21, [48, 88, 63, 16, 102, 36, 68], ⟨37, true, (1133/5000)⟩⟩, ⟨.polynomial 73, [0, 20, 32, 17, 48, 89, 70], ⟨78, true, (45021/200000)⟩⟩]
def state85 : List Endpoint := [⟨78, true, (45021/200000)⟩, ⟨37, true, (1133/5000)⟩, ⟨136, true, (7979/50000)⟩, ⟨36, true, (6669/40000)⟩, ⟨578, true, (240469/1000000)⟩, ⟨47, true, (182103/1000000)⟩, ⟨268, true, (12543/100000)⟩, ⟨346, true, (103227/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 122, [99, 90, 64, 43, 62, 68, 71], ⟨267, true, (72289/500000)⟩⟩, ⟨.polynomial 95, [100, 32, 94, 44, 25, 69, 72], ⟨269, true, (210953/1000000)⟩⟩, ⟨.polynomial 22, [89, 45, 97, 34, 15, 92, 80], ⟨257, true, (554/3125)⟩⟩, ⟨.polynomial 74, [108, 90, 42, 107, 105, 0, 87], ⟨157, true, (55391/500000)⟩⟩, ⟨.polynomial 113, [58, 0, 48, 107, 57, 94, 87], ⟨127, true, (190679/1000000)⟩⟩, ⟨.polynomial 77, [110, 79, 44, 106, 107, 11, 89], ⟨168, true, (63649/500000)⟩⟩, ⟨.polynomial 123, [96, 67, 15, 95, 43, 0, 77], ⟨678, true, (132347/1000000)⟩⟩, ⟨.polynomial 78, [38, 68, 41, 96, 42, 1, 78], ⟨689, true, (1627/6250)⟩⟩]
def state86 : List Endpoint := [⟨689, true, (1627/6250)⟩, ⟨678, true, (132347/1000000)⟩, ⟨168, true, (63649/500000)⟩, ⟨127, true, (190679/1000000)⟩, ⟨157, true, (55391/500000)⟩, ⟨257, true, (554/3125)⟩, ⟨269, true, (210953/1000000)⟩, ⟨267, true, (72289/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨689, true, (1627/6250)⟩, ⟨678, true, (132347/1000000)⟩, ⟨168, true, (63649/500000)⟩, ⟨127, true, (190679/1000000)⟩, ⟨157, true, (55391/500000)⟩, ⟨257, true, (554/3125)⟩, ⟨269, true, (210953/1000000)⟩, ⟨267, true, (72289/500000)⟩, ⟨78, true, (45021/200000)⟩, ⟨37, true, (1133/5000)⟩, ⟨136, true, (7979/50000)⟩, ⟨36, true, (6669/40000)⟩, ⟨578, true, (240469/1000000)⟩, ⟨47, true, (182103/1000000)⟩, ⟨268, true, (12543/100000)⟩, ⟨346, true, (103227/1000000)⟩, ⟨79, true, (23543/200000)⟩, ⟨137, true, (45859/250000)⟩, ⟨479, true, (195419/1000000)⟩, ⟨359, true, (73473/500000)⟩, ⟨789, true, (20719/100000)⟩, ⟨178, true, (3669/31250)⟩, ⟨46, true, (140957/1000000)⟩, ⟨14, true, (40341/250000)⟩, ⟨59, true, (99531/1000000)⟩, ⟨489, true, (49407/500000)⟩, ⟨148, true, (158301/1000000)⟩, ⟨248, true, (105039/1000000)⟩, ⟨48, true, (9877/62500)⟩, ⟨239, true, (175797/1000000)⟩, ⟨123, true, (46651/500000)⟩, ⟨235, true, (75131/500000)⟩, ⟨18, true, (15757/100000)⟩, ⟨15, true, (95061/1000000)⟩, ⟨169, true, (356149/1000000)⟩, ⟨124, true, (253773/500000)⟩, ⟨245, true, (205191/500000)⟩, ⟨56, true, (202359/500000)⟩, ⟨38, true, (48481/125000)⟩, ⟨479, false, (173003/500000)⟩, ⟨347, false, (454921/1000000)⟩, ⟨27, true, (226901/1000000)⟩, ⟨26, true, (100329/500000)⟩, ⟨457, true, (27367/125000)⟩, ⟨368, true, (13479/100000)⟩, ⟨179, true, (136467/1000000)⟩, ⟨367, true, (51917/500000)⟩, ⟨357, true, (200309/1000000)⟩, ⟨469, true, (241919/1000000)⟩, ⟨467, true, (168467/1000000)⟩, ⟨146, true, (207833/1000000)⟩, ⟨145, false, (272377/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 51, 52, 55, 57, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 96, [82, 20, 74, 16, 38, 71, 61], ⟨379, true, (115163/1000000)⟩⟩, ⟨.polynomial 80, [43, 23, 74], ⟨24, true, (86923/200000)⟩⟩, ⟨.polynomial 124, [43, 82, 7], ⟨25, true, (497181/1000000)⟩⟩, ⟨.polynomial 97, [64, 80, 17], ⟨26, false, (11161/31250)⟩⟩, ⟨.polynomial 97, [46, 81, 18], ⟨28, true, (26193/62500)⟩⟩, ⟨.polynomial 26, [65, 21, 76], ⟨27, false, (364867/1000000)⟩⟩, ⟨.polynomial 26, [47, 22, 77], ⟨29, true, (27351/62500)⟩⟩, ⟨.polynomial 81, [18, 29, 22], ⟨34, true, (410909/1000000)⟩⟩]
def state87 : List Endpoint := [⟨34, true, (410909/1000000)⟩, ⟨29, true, (27351/62500)⟩, ⟨27, false, (364867/1000000)⟩, ⟨28, true, (26193/62500)⟩, ⟨26, false, (11161/31250)⟩, ⟨25, true, (497181/1000000)⟩, ⟨24, true, (86923/200000)⟩, ⟨379, true, (115163/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 131, [17, 88, 55], ⟨35, true, (519909/1000000)⟩⟩, ⟨.polynomial 28, [22, 89, 52], ⟨45, true, (494039/1000000)⟩⟩, ⟨.polynomial 29, [23, 26, 28], ⟨49, true, (495237/1000000)⟩⟩, ⟨.polynomial 83, [91, 19, 23], ⟨58, true, (279287/500000)⟩⟩, ⟨.polynomial 30, [20, 28, 32], ⟨89, true, (55001/100000)⟩⟩, ⟨.polynomial 125, [86, 20, 62], ⟨247, true, (81209/200000)⟩⟩, ⟨.polynomial 32, [87, 20, 62], ⟨249, true, (34117/62500)⟩⟩, ⟨.polynomial 114, [68, 86, 54], ⟨249, false, (425003/500000)⟩⟩]
def state88 : List Endpoint := [⟨249, false, (425003/500000)⟩, ⟨249, true, (34117/62500)⟩, ⟨247, true, (81209/200000)⟩, ⟨89, true, (55001/100000)⟩, ⟨58, true, (279287/500000)⟩, ⟨49, true, (495237/1000000)⟩, ⟨45, true, (494039/1000000)⟩, ⟨35, true, (519909/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 36, [30, 22, 16], ⟨289, true, (596703/1000000)⟩⟩, ⟨.polynomial 115, [32, 27, 67], ⟨134, true, (5883/12500)⟩⟩, ⟨.polynomial 99, [65, 35, 22], ⟨135, true, (494527/1000000)⟩⟩, ⟨.polynomial 126, [65, 63, 20], ⟨378, true, (370971/1000000)⟩⟩, ⟨.polynomial 38, [63, 86, 24], ⟨145, true, (211359/500000)⟩⟩, ⟨.polynomial 38, [72, 87, 25], ⟨457, false, (85243/250000)⟩⟩, ⟨.polynomial 39, [88, 40, 67], ⟨149, true, (212443/500000)⟩⟩, ⟨.polynomial 41, [44, 68, 43], ⟨189, true, (92213/200000)⟩⟩]
def state89 : List Endpoint := [⟨189, true, (92213/200000)⟩, ⟨149, true, (212443/500000)⟩, ⟨457, false, (85243/250000)⟩, ⟨145, true, (211359/500000)⟩, ⟨378, true, (370971/1000000)⟩, ⟨135, true, (494527/1000000)⟩, ⟨134, true, (5883/12500)⟩, ⟨289, true, (596703/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 127, [57], ⟨13, true, (95061/1000000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (288641/500000)⟩⟩, ⟨.polynomial 44, [8], ⟨145, false, (6617/12500)⟩⟩, ⟨.polynomial 101, [8], ⟨345, false, (505473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 33, 108, 69, 56, 55, 96], ⟨478, true, (111331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 43, 106, 71, 19, 65, 97], ⟨456, true, (9267/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 44, 107, 72, 53, 65, 56], ⟨146, true, (215397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 45, 108, 73, 44, 17, 2], ⟨467, true, (43593/250000)⟩⟩]
def state90 : List Endpoint := [⟨467, true, (43593/250000)⟩, ⟨146, true, (215397/1000000)⟩, ⟨456, true, (9267/40000)⟩, ⟨478, true, (111331/1000000)⟩, ⟨345, false, (505473/1000000)⟩, ⟨145, false, (6617/12500)⟩, ⟨134, false, (288641/500000)⟩, ⟨13, true, (95061/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 46, 109, 74, 21, 17, 57], ⟨469, true, (51487/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [94, 47, 110, 75, 112, 36, 54], ⟨167, true, (117291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [94, 105, 50, 75, 25, 65, 53], ⟨357, true, (41577/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [95, 106, 51, 76, 46, 110, 104], ⟨367, true, (6557/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [96, 107, 52, 77, 26, 72, 103], ⟨457, true, (222707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [97, 108, 53, 78, 24, 20], ⟨789, true, (105451/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 1, 118, 51, 116, 15, 102], ⟨179, true, (34433/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [97, 1, 55, 47, 121, 113, 68], ⟨237, true, (14283/125000)⟩⟩]
def state91 : List Endpoint := [⟨237, true, (14283/125000)⟩, ⟨179, true, (34433/250000)⟩, ⟨789, true, (105451/500000)⟩, ⟨457, true, (222707/1000000)⟩, ⟨367, true, (6557/62500)⟩, ⟨357, true, (41577/200000)⟩, ⟨167, true, (117291/1000000)⟩, ⟨469, true, (51487/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [93, 8, 47, 113, 114, 110, 20], ⟨368, true, (68151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [25, 8, 47, 114, 122, 64, 119], ⟨16, true, (54983/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [99, 3, 113, 45, 99], ⟨127, false, (6897/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [100, 4, 114, 46, 28, 20], ⟨479, true, (199273/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,9, false⟩, [101, 5, 115, 47, 50, 78], ⟨679, true, (13503/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [102, 6, 116, 48, 28, 21], ⟨789, true, (108641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [20, 15, 56, 61, 20], ⟨136, false, (129329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [87, 15, 11, 62, 77, 82, 50], ⟨126, true, (210929/1000000)⟩⟩]
def state92 : List Endpoint := [⟨126, true, (210929/1000000)⟩, ⟨136, false, (129329/500000)⟩, ⟨789, true, (108641/500000)⟩, ⟨679, true, (13503/125000)⟩, ⟨479, true, (199273/1000000)⟩, ⟨127, false, (6897/20000)⟩, ⟨16, true, (54983/500000)⟩, ⟨368, true, (68151/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨126, true, (210929/1000000)⟩, ⟨136, false, (129329/500000)⟩, ⟨789, true, (108641/500000)⟩, ⟨679, true, (13503/125000)⟩, ⟨479, true, (199273/1000000)⟩, ⟨127, false, (6897/20000)⟩, ⟨16, true, (54983/500000)⟩, ⟨368, true, (68151/500000)⟩, ⟨237, true, (14283/125000)⟩, ⟨179, true, (34433/250000)⟩, ⟨457, true, (222707/1000000)⟩, ⟨367, true, (6557/62500)⟩, ⟨357, true, (41577/200000)⟩, ⟨167, true, (117291/1000000)⟩, ⟨469, true, (51487/200000)⟩, ⟨467, true, (43593/250000)⟩, ⟨146, true, (215397/1000000)⟩, ⟨456, true, (9267/40000)⟩, ⟨478, true, (111331/1000000)⟩, ⟨345, false, (505473/1000000)⟩, ⟨145, false, (6617/12500)⟩, ⟨134, false, (288641/500000)⟩, ⟨13, true, (95061/1000000)⟩, ⟨457, false, (85243/250000)⟩, ⟨135, true, (494527/1000000)⟩, ⟨134, true, (5883/12500)⟩, ⟨289, true, (596703/1000000)⟩, ⟨58, true, (279287/500000)⟩, ⟨35, true, (519909/1000000)⟩, ⟨34, true, (410909/1000000)⟩, ⟨29, true, (27351/62500)⟩, ⟨27, false, (364867/1000000)⟩, ⟨28, true, (26193/62500)⟩, ⟨26, false, (11161/31250)⟩, ⟨25, true, (497181/1000000)⟩, ⟨24, true, (86923/200000)⟩, ⟨379, true, (115163/1000000)⟩, ⟨689, true, (1627/6250)⟩, ⟨678, true, (132347/1000000)⟩, ⟨168, true, (63649/500000)⟩, ⟨127, true, (190679/1000000)⟩, ⟨157, true, (55391/500000)⟩, ⟨257, true, (554/3125)⟩, ⟨269, true, (210953/1000000)⟩, ⟨267, true, (72289/500000)⟩, ⟨136, true, (7979/50000)⟩, ⟨36, true, (6669/40000)⟩, ⟨578, true, (240469/1000000)⟩, ⟨47, true, (182103/1000000)⟩, ⟨268, true, (12543/100000)⟩, ⟨346, true, (103227/1000000)⟩, ⟨79, true, (23543/200000)⟩, ⟨178, true, (3669/31250)⟩, ⟨46, true, (140957/1000000)⟩, ⟨59, true, (99531/1000000)⟩, ⟨48, true, (9877/62500)⟩, ⟨239, true, (175797/1000000)⟩, ⟨18, true, (15757/100000)⟩, ⟨56, true, (202359/500000)⟩, ⟨347, false, (454921/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 29, 30, 31, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 69, 70, 72, 76, 77, 80, 85, 88, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [59, 15, 11, 50, 19, 23], ⟨456, false, (43947/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [64, 38, 78, 8, 91, 33, 31], ⟨26, true, (102513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [22, 43, 76, 12, 37, 36, 91], ⟨27, true, (235499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 44, 77, 13, 32, 31, 25], ⟨37, true, (235799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 45, 78, 14, 57, 62, 10], ⟨67, true, (84117/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [25, 46, 79, 15, 60, 32, 62], ⟨78, true, (57029/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 47, 80, 16, 25, 27], ⟨347, false, (27741/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [27, 48, 81, 17, 32, 31], ⟨137, true, (185373/1000000)⟩⟩]
def state93 : List Endpoint := [⟨137, true, (185373/1000000)⟩, ⟨347, false, (27741/62500)⟩, ⟨78, true, (57029/250000)⟩, ⟨67, true, (84117/500000)⟩, ⟨37, true, (235799/1000000)⟩, ⟨27, true, (235499/1000000)⟩, ⟨26, true, (102513/500000)⟩, ⟨456, false, (43947/125000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [28, 49, 82, 18, 28], ⟨457, false, (162789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [29, 50, 83, 19, 84, 71], ⟨479, false, (84417/250000)⟩⟩, ⟨.polynomial 45, [7, 98, 52], ⟨25, true, (505779/1000000)⟩⟩, ⟨.polynomial 0, [9, 96, 60], ⟨28, true, (13233/31250)⟩⟩, ⟨.polynomial 1, [9, 63, 91], ⟨29, true, (223107/500000)⟩⟩, ⟨.polynomial 86, [9, 101, 25], ⟨35, true, (134171/250000)⟩⟩, ⟨.polynomial 46, [60, 99, 21], ⟨38, true, (396027/1000000)⟩⟩, ⟨.polynomial 48, [63, 103, 25], ⟨45, true, (49781/100000)⟩⟩]
def state94 : List Endpoint := [⟨45, true, (49781/100000)⟩, ⟨38, true, (396027/1000000)⟩, ⟨35, true, (134171/250000)⟩, ⟨29, true, (223107/500000)⟩, ⟨28, true, (13233/31250)⟩, ⟨25, true, (505779/1000000)⟩, ⟨479, false, (84417/250000)⟩, ⟨457, false, (162789/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 51, [104, 10, 63], ⟨58, true, (112317/200000)⟩⟩, ⟨.polynomial 53, [11, 68, 19], ⟨89, true, (563113/1000000)⟩⟩, ⟨.polynomial 54, [99, 98, 35], ⟨245, true, (16707/40000)⟩⟩, ⟨.polynomial 87, [100, 19, 35], ⟨124, true, (259663/500000)⟩⟩, ⟨.polynomial 55, [101, 64, 35], ⟨247, true, (8239/20000)⟩⟩, ⟨.polynomial 56, [102, 64, 35], ⟨249, true, (140347/250000)⟩⟩, ⟨.polynomial 57, [22, 71, 61], ⟨128, true, (463657/1000000)⟩⟩, ⟨.polynomial 2, [63, 102, 32], ⟨129, true, (421411/1000000)⟩⟩]
def state95 : List Endpoint := [⟨129, true, (421411/1000000)⟩, ⟨128, true, (463657/1000000)⟩, ⟨249, true, (140347/250000)⟩, ⟨247, true, (8239/20000)⟩, ⟨124, true, (259663/500000)⟩, ⟨245, true, (16707/40000)⟩, ⟨89, true, (563113/1000000)⟩, ⟨58, true, (112317/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 108, [74, 69, 40], ⟨134, true, (119551/250000)⟩⟩, ⟨.polynomial 59, [75, 36, 40], ⟨347, true, (382511/1000000)⟩⟩, ⟨.polynomial 59, [19, 37, 41], ⟨346, false, (41143/250000)⟩⟩, ⟨.polynomial 60, [77, 104, 41], ⟨349, true, (226831/500000)⟩⟩, ⟨.polynomial 61, [20, 64, 37], ⟨139, true, (109567/250000)⟩⟩, ⟨.polynomial 62, [40, 36, 67], ⟨378, true, (373561/1000000)⟩⟩, ⟨.polynomial 63, [40, 104, 71], ⟨145, true, (426489/1000000)⟩⟩, ⟨.polynomial 64, [105, 35, 40], ⟨149, true, (86001/200000)⟩⟩]
def state96 : List Endpoint := [⟨149, true, (86001/200000)⟩, ⟨145, true, (426489/1000000)⟩, ⟨378, true, (373561/1000000)⟩, ⟨139, true, (109567/250000)⟩, ⟨349, true, (226831/500000)⟩, ⟨346, false, (41143/250000)⟩, ⟨347, true, (382511/1000000)⟩, ⟨134, true, (119551/250000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨149, true, (86001/200000)⟩, ⟨145, true, (426489/1000000)⟩, ⟨378, true, (373561/1000000)⟩, ⟨139, true, (109567/250000)⟩, ⟨349, true, (226831/500000)⟩, ⟨346, false, (41143/250000)⟩, ⟨347, true, (382511/1000000)⟩, ⟨134, true, (119551/250000)⟩, ⟨129, true, (421411/1000000)⟩, ⟨128, true, (463657/1000000)⟩, ⟨249, true, (140347/250000)⟩, ⟨247, true, (8239/20000)⟩, ⟨124, true, (259663/500000)⟩, ⟨245, true, (16707/40000)⟩, ⟨89, true, (563113/1000000)⟩, ⟨58, true, (112317/200000)⟩, ⟨45, true, (49781/100000)⟩, ⟨38, true, (396027/1000000)⟩, ⟨35, true, (134171/250000)⟩, ⟨29, true, (223107/500000)⟩, ⟨28, true, (13233/31250)⟩, ⟨25, true, (505779/1000000)⟩, ⟨479, false, (84417/250000)⟩, ⟨457, false, (162789/500000)⟩, ⟨347, false, (27741/62500)⟩, ⟨78, true, (57029/250000)⟩, ⟨67, true, (84117/500000)⟩, ⟨27, true, (235499/1000000)⟩, ⟨26, true, (102513/500000)⟩, ⟨456, false, (43947/125000)⟩, ⟨136, false, (129329/500000)⟩, ⟨789, true, (108641/500000)⟩, ⟨679, true, (13503/125000)⟩, ⟨127, false, (6897/20000)⟩, ⟨368, true, (68151/500000)⟩, ⟨237, true, (14283/125000)⟩, ⟨179, true, (34433/250000)⟩, ⟨457, true, (222707/1000000)⟩, ⟨367, true, (6557/62500)⟩, ⟨357, true, (41577/200000)⟩, ⟨167, true, (117291/1000000)⟩, ⟨469, true, (51487/200000)⟩, ⟨467, true, (43593/250000)⟩, ⟨146, true, (215397/1000000)⟩, ⟨478, true, (111331/1000000)⟩, ⟨345, false, (505473/1000000)⟩, ⟨145, false, (6617/12500)⟩, ⟨134, false, (288641/500000)⟩, ⟨289, true, (596703/1000000)⟩, ⟨27, false, (364867/1000000)⟩, ⟨26, false, (11161/31250)⟩, ⟨689, true, (1627/6250)⟩, ⟨157, true, (55391/500000)⟩, ⟨269, true, (210953/1000000)⟩, ⟨47, true, (182103/1000000)⟩, ⟨178, true, (3669/31250)⟩, ⟨46, true, (140957/1000000)⟩, ⟨59, true, (99531/1000000)⟩, ⟨239, true, (175797/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 58, 63, 65, 69, 73, 75, 80, 84, 85, 86, 88, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 65, [40, 36, 32], ⟨169, true, (363047/1000000)⟩⟩, ⟨.polynomial 102, [56, 37, 32], ⟨189, true, (236211/500000)⟩⟩, ⟨.polynomial 116, [23, 86, 89, 59, 68], ⟨15, true, (97803/1000000)⟩⟩, ⟨.polynomial 89, [90, 28, 23, 88, 52], ⟨18, true, (166077/1000000)⟩⟩, ⟨.polynomial 66, [92, 82, 25, 85, 54], ⟨235, true, (77959/500000)⟩⟩, ⟨.polynomial 128, [93, 13, 92, 63, 71], ⟨123, true, (48247/500000)⟩⟩, ⟨.polynomial 109, [0, 81, 87, 9, 36], ⟨239, true, (12017/62500)⟩⟩, ⟨.polynomial 132, [23, 78, 63, 81, 36], ⟨48, true, (21121/125000)⟩⟩]
def state97 : List Endpoint := [⟨48, true, (21121/125000)⟩, ⟨239, true, (12017/62500)⟩, ⟨123, true, (48247/500000)⟩, ⟨235, true, (77959/500000)⟩, ⟨18, true, (166077/1000000)⟩, ⟨15, true, (97803/1000000)⟩, ⟨189, true, (236211/500000)⟩, ⟨169, true, (363047/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 133, [90, 52, 19, 84, 32], ⟨248, true, (109641/1000000)⟩⟩, ⟨.polynomial 134, [15, 83, 85, 46, 54], ⟨478, true, (111351/1000000)⟩⟩, ⟨.polynomial 129, [11, 81, 84, 53, 39], ⟨148, true, (169793/1000000)⟩⟩, ⟨.polynomial 117, [85, 11, 84, 0, 57], ⟨489, true, (52687/500000)⟩⟩, ⟨.polynomial 118, [28, 82, 9, 85, 58], ⟨59, true, (104639/1000000)⟩⟩, ⟨.polynomial 5, [100, 85, 98, 25, 46], ⟨14, true, (165133/1000000)⟩⟩, ⟨.polynomial 130, [95, 56, 93, 52, 19], ⟨267, true, (2466/15625)⟩⟩, ⟨.polynomial 135, [21, 67, 54, 87, 38], ⟨137, true, (37907/200000)⟩⟩]
def state98 : List Endpoint := [⟨137, true, (37907/200000)⟩, ⟨267, true, (2466/15625)⟩, ⟨14, true, (165133/1000000)⟩, ⟨59, true, (104639/1000000)⟩, ⟨489, true, (52687/500000)⟩, ⟨148, true, (169793/1000000)⟩, ⟨478, true, (111351/1000000)⟩, ⟨248, true, (109641/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 104, [0, 6, 18, 88, 40], ⟨178, true, (6291/50000)⟩⟩, ⟨.polynomial 136, [10, 53, 94, 20, 80], ⟨379, true, (58411/500000)⟩⟩, ⟨.polynomial 69, [28, 87, 95, 91, 40], ⟨259, true, (18023/100000)⟩⟩, ⟨.polynomial 137, [72, 55, 96, 18, 82], ⟨679, true, (54569/500000)⟩⟩, ⟨.polynomial 112, [97, 18, 68, 56, 83], ⟨789, true, (109559/500000)⟩⟩, ⟨.polynomial 92, [25, 90, 3, 94, 43], ⟨359, true, (157121/1000000)⟩⟩, ⟨.polynomial 6, [34, 108, 94, 43, 33, 19, 87], ⟨127, true, (196557/1000000)⟩⟩, ⟨.polynomial 7, [34, 10, 100, 39, 33, 109, 91], ⟨479, true, (205233/1000000)⟩⟩]
def state99 : List Endpoint := [⟨479, true, (205233/1000000)⟩, ⟨127, true, (196557/1000000)⟩, ⟨359, true, (157121/1000000)⟩, ⟨789, true, (109559/500000)⟩, ⟨679, true, (54569/500000)⟩, ⟨259, true, (18023/100000)⟩, ⟨379, true, (58411/500000)⟩, ⟨178, true, (6291/50000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 9, [31, 110, 96, 42, 30, 21, 89], ⟨137, true, (191007/1000000)⟩⟩, ⟨.polynomial 93, [95, 79, 25, 111, 98, 110, 71], ⟨79, true, (30969/250000)⟩⟩, ⟨.polynomial 105, [108, 109, 105, 43, 107, 18, 93], ⟨346, true, (21263/200000)⟩⟩, ⟨.polynomial 138, [99, 44, 2, 19, 33, 23, 74], ⟨78, true, (919/4000)⟩⟩, ⟨.polynomial 94, [18, 109, 30, 107, 104, 13, 52], ⟨268, true, (13467/100000)⟩⟩, ⟨.polynomial 139, [45, 106, 115, 39, 83, 10, 95], ⟨457, true, (228161/1000000)⟩⟩, ⟨.polynomial 17, [16, 107, 102, 49, 115, 40, 93], ⟨47, true, (37897/200000)⟩⟩, ⟨.polynomial 140, [102, 50, 114, 41, 23, 84, 93], ⟨46, true, (73789/500000)⟩⟩]
def state100 : List Endpoint := [⟨46, true, (73789/500000)⟩, ⟨47, true, (37897/200000)⟩, ⟨457, true, (228161/1000000)⟩, ⟨268, true, (13467/100000)⟩, ⟨78, true, (919/4000)⟩, ⟨346, true, (21263/200000)⟩, ⟨79, true, (30969/250000)⟩, ⟨137, true, (191007/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨46, true, (73789/500000)⟩, ⟨47, true, (37897/200000)⟩, ⟨457, true, (228161/1000000)⟩, ⟨268, true, (13467/100000)⟩, ⟨78, true, (919/4000)⟩, ⟨346, true, (21263/200000)⟩, ⟨79, true, (30969/250000)⟩, ⟨137, true, (191007/1000000)⟩, ⟨479, true, (205233/1000000)⟩, ⟨127, true, (196557/1000000)⟩, ⟨359, true, (157121/1000000)⟩, ⟨789, true, (109559/500000)⟩, ⟨679, true, (54569/500000)⟩, ⟨259, true, (18023/100000)⟩, ⟨178, true, (6291/50000)⟩, ⟨267, true, (2466/15625)⟩, ⟨14, true, (165133/1000000)⟩, ⟨59, true, (104639/1000000)⟩, ⟨489, true, (52687/500000)⟩, ⟨148, true, (169793/1000000)⟩, ⟨248, true, (109641/1000000)⟩, ⟨48, true, (21121/125000)⟩, ⟨239, true, (12017/62500)⟩, ⟨123, true, (48247/500000)⟩, ⟨235, true, (77959/500000)⟩, ⟨18, true, (166077/1000000)⟩, ⟨15, true, (97803/1000000)⟩, ⟨189, true, (236211/500000)⟩, ⟨149, true, (86001/200000)⟩, ⟨145, true, (426489/1000000)⟩, ⟨378, true, (373561/1000000)⟩, ⟨139, true, (109567/250000)⟩, ⟨349, true, (226831/500000)⟩, ⟨134, true, (119551/250000)⟩, ⟨129, true, (421411/1000000)⟩, ⟨128, true, (463657/1000000)⟩, ⟨124, true, (259663/500000)⟩, ⟨245, true, (16707/40000)⟩, ⟨89, true, (563113/1000000)⟩, ⟨58, true, (112317/200000)⟩, ⟨38, true, (396027/1000000)⟩, ⟨35, true, (134171/250000)⟩, ⟨29, true, (223107/500000)⟩, ⟨28, true, (13233/31250)⟩, ⟨479, false, (84417/250000)⟩, ⟨347, false, (27741/62500)⟩, ⟨67, true, (84117/500000)⟩, ⟨27, true, (235499/1000000)⟩, ⟨26, true, (102513/500000)⟩, ⟨368, true, (68151/500000)⟩, ⟨237, true, (14283/125000)⟩, ⟨179, true, (34433/250000)⟩, ⟨367, true, (6557/62500)⟩, ⟨357, true, (41577/200000)⟩, ⟨469, true, (51487/200000)⟩, ⟨467, true, (43593/250000)⟩, ⟨146, true, (215397/1000000)⟩, ⟨145, false, (6617/12500)⟩, ⟨134, false, (288641/500000)⟩, ⟨289, true, (596703/1000000)⟩, ⟨689, true, (1627/6250)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 39, 40, 41, 44, 45, 46, 47, 49, 50, 51, 52, 54, 56, 58, 59, 60, 66, 67, 68, 70, 71, 73, 74, 75, 78, 79, 80, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 141, [26, 79, 85, 13, 86, 34, 68], ⟨157, true, (113013/1000000)⟩⟩, ⟨.polynomial 121, [87, 60, 5, 14, 40, 80, 69], ⟨578, true, (259091/1000000)⟩⟩, ⟨.polynomial 71, [45, 79, 40, 84, 44, 51, 66], ⟨36, true, (174069/1000000)⟩⟩, ⟨.polynomial 106, [38, 80, 30, 85, 37, 52, 67], ⟨136, true, (32971/200000)⟩⟩, ⟨.polynomial 142, [40, 56, 60, 54, 84, 11, 49], ⟨126, true, (109111/500000)⟩⟩, ⟨.polynomial 21, [46, 79, 58, 21, 91, 38, 62], ⟨37, true, (60787/250000)⟩⟩, ⟨.polynomial 73, [0, 25, 36, 22, 46, 80, 64], ⟨78, true, (242173/1000000)⟩⟩, ⟨.polynomial 95, [89, 35, 84, 43, 29, 63, 65], ⟨269, true, (112339/500000)⟩⟩]
def state101 : List Endpoint := [⟨269, true, (112339/500000)⟩, ⟨78, true, (242173/1000000)⟩, ⟨37, true, (60787/250000)⟩, ⟨126, true, (109111/500000)⟩, ⟨136, true, (32971/200000)⟩, ⟨36, true, (174069/1000000)⟩, ⟨578, true, (259091/1000000)⟩, ⟨157, true, (113013/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 22, [79, 44, 87, 37, 21, 82, 71], ⟨257, true, (181941/1000000)⟩⟩, ⟨.polynomial 77, [96, 69, 43, 92, 93, 12, 77], ⟨168, true, (13191/100000)⟩⟩, ⟨.polynomial 78, [38, 59, 41, 83, 42, 0, 68], ⟨689, true, (55159/200000)⟩⟩, ⟨.polynomial 96, [99, 22, 92, 17, 51, 90, 80], ⟨379, true, (119407/1000000)⟩⟩, ⟨.polynomial 80, [60, 12, 92], ⟨24, true, (111401/250000)⟩⟩, ⟨.polynomial 124, [60, 99, 4], ⟨25, true, (12761/25000)⟩⟩, ⟨.polynomial 26, [82, 20, 93], ⟨27, false, (179353/500000)⟩⟩, ⟨.polynomial 131, [9, 101, 68], ⟨35, true, (544033/1000000)⟩⟩]
def state102 : List Endpoint := [⟨35, true, (544033/1000000)⟩, ⟨27, false, (179353/500000)⟩, ⟨25, true, (12761/25000)⟩, ⟨24, true, (111401/250000)⟩, ⟨379, true, (119407/1000000)⟩, ⟨689, true, (55159/200000)⟩, ⟨168, true, (13191/100000)⟩, ⟨257, true, (181941/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 27, [10, 22, 4], ⟨39, true, (486431/1000000)⟩⟩, ⟨.polynomial 28, [18, 103, 19], ⟨45, true, (255323/500000)⟩⟩, ⟨.polynomial 29, [19, 24, 26], ⟨49, true, (259297/500000)⟩⟩, ⟨.polynomial 83, [105, 12, 17], ⟨58, true, (74283/125000)⟩⟩, ⟨.polynomial 143, [66, 26, 32], ⟨69, true, (12539/31250)⟩⟩, ⟨.polynomial 30, [14, 27, 32], ⟨89, true, (585167/1000000)⟩⟩, ⟨.polynomial 144, [102, 17, 78], ⟨124, true, (526619/1000000)⟩⟩, ⟨.polynomial 125, [103, 38, 78], ⟨247, true, (106299/250000)⟩⟩]
def state103 : List Endpoint := [⟨247, true, (106299/250000)⟩, ⟨124, true, (526619/1000000)⟩, ⟨89, true, (585167/1000000)⟩, ⟨69, true, (12539/31250)⟩, ⟨58, true, (74283/125000)⟩, ⟨49, true, (259297/500000)⟩, ⟨45, true, (255323/500000)⟩, ⟨39, true, (486431/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 32, [104, 16, 78], ⟨249, true, (575113/1000000)⟩⟩, ⟨.polynomial 114, [87, 104, 69], ⟨249, false, (210417/250000)⟩⟩, ⟨.polynomial 145, [17, 35, 25], ⟨125, true, (491511/1000000)⟩⟩, ⟨.polynomial 36, [30, 19, 16], ⟨289, true, (635143/1000000)⟩⟩, ⟨.polynomial 115, [33, 24, 84], ⟨134, true, (486567/1000000)⟩⟩, ⟨.polynomial 99, [82, 36, 28], ⟨135, true, (102381/200000)⟩⟩, ⟨.polynomial 146, [79, 107, 19], ⟨389, true, (505097/1000000)⟩⟩, ⟨.polynomial 38, [33, 105, 30], ⟨145, true, (217087/500000)⟩⟩]
def state104 : List Endpoint := [⟨145, true, (217087/500000)⟩, ⟨389, true, (505097/1000000)⟩, ⟨135, true, (102381/200000)⟩, ⟨134, true, (486567/1000000)⟩, ⟨289, true, (635143/1000000)⟩, ⟨125, true, (491511/1000000)⟩, ⟨249, false, (210417/250000)⟩, ⟨249, true, (575113/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨145, true, (217087/500000)⟩, ⟨389, true, (505097/1000000)⟩, ⟨135, true, (102381/200000)⟩, ⟨134, true, (486567/1000000)⟩, ⟨289, true, (635143/1000000)⟩, ⟨125, true, (491511/1000000)⟩, ⟨249, false, (210417/250000)⟩, ⟨249, true, (575113/1000000)⟩, ⟨247, true, (106299/250000)⟩, ⟨124, true, (526619/1000000)⟩, ⟨89, true, (585167/1000000)⟩, ⟨69, true, (12539/31250)⟩, ⟨58, true, (74283/125000)⟩, ⟨49, true, (259297/500000)⟩, ⟨45, true, (255323/500000)⟩, ⟨39, true, (486431/1000000)⟩, ⟨35, true, (544033/1000000)⟩, ⟨27, false, (179353/500000)⟩, ⟨25, true, (12761/25000)⟩, ⟨24, true, (111401/250000)⟩, ⟨168, true, (13191/100000)⟩, ⟨257, true, (181941/1000000)⟩, ⟨269, true, (112339/500000)⟩, ⟨78, true, (242173/1000000)⟩, ⟨136, true, (32971/200000)⟩, ⟨36, true, (174069/1000000)⟩, ⟨578, true, (259091/1000000)⟩, ⟨157, true, (113013/1000000)⟩, ⟨46, true, (73789/500000)⟩, ⟨47, true, (37897/200000)⟩, ⟨268, true, (13467/100000)⟩, ⟨346, true, (21263/200000)⟩, ⟨79, true, (30969/250000)⟩, ⟨479, true, (205233/1000000)⟩, ⟨127, true, (196557/1000000)⟩, ⟨359, true, (157121/1000000)⟩, ⟨789, true, (109559/500000)⟩, ⟨178, true, (6291/50000)⟩, ⟨267, true, (2466/15625)⟩, ⟨14, true, (165133/1000000)⟩, ⟨59, true, (104639/1000000)⟩, ⟨489, true, (52687/500000)⟩, ⟨148, true, (169793/1000000)⟩, ⟨248, true, (109641/1000000)⟩, ⟨48, true, (21121/125000)⟩, ⟨239, true, (12017/62500)⟩, ⟨123, true, (48247/500000)⟩, ⟨235, true, (77959/500000)⟩, ⟨18, true, (166077/1000000)⟩, ⟨245, true, (16707/40000)⟩, ⟨347, false, (27741/62500)⟩, ⟨27, true, (235499/1000000)⟩, ⟨26, true, (102513/500000)⟩, ⟨179, true, (34433/250000)⟩, ⟨145, false, (6617/12500)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 69, 77, 79, 80, 83, 89, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 38, [54, 67, 27], ⟨457, false, (323347/1000000)⟩⟩, ⟨.polynomial 39, [68, 34, 54], ⟨149, true, (87193/200000)⟩⟩, ⟨.polynomial 40, [29, 28, 39], ⟨158, true, (124481/250000)⟩⟩, ⟨.polynomial 41, [40, 56, 39], ⟨189, true, (48267/100000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (282913/500000)⟩⟩, ⟨.polynomial 44, [8], ⟨145, false, (513433/1000000)⟩⟩, ⟨.polynomial 101, [8], ⟨345, false, (97619/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 28, 86, 58, 51, 50, 76], ⟨478, true, (57637/500000)⟩⟩]
def state105 : List Endpoint := [⟨478, true, (57637/500000)⟩, ⟨345, false, (97619/200000)⟩, ⟨145, false, (513433/1000000)⟩, ⟨134, false, (282913/500000)⟩, ⟨189, true, (48267/100000)⟩, ⟨158, true, (124481/250000)⟩, ⟨149, true, (87193/200000)⟩, ⟨457, false, (323347/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 38, 84, 60, 47, 17, 50], ⟨146, true, (563/2500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 39, 85, 61, 38, 17, 1], ⟨467, true, (182713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 40, 86, 62, 23, 17, 51], ⟨469, true, (138977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 41, 87, 63, 89, 45, 48], ⟨167, true, (60711/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [73, 84, 44, 63, 28, 59, 47], ⟨357, true, (2739/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [74, 85, 45, 64, 38, 88, 83], ⟨367, true, (53049/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [75, 86, 46, 65, 29, 59], ⟨379, true, (4799/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 87, 47, 66, 29, 64, 83], ⟨457, true, (230357/1000000)⟩⟩]
def state106 : List Endpoint := [⟨457, true, (230357/1000000)⟩, ⟨379, true, (4799/40000)⟩, ⟨367, true, (53049/500000)⟩, ⟨357, true, (2739/12500)⟩, ⟨167, true, (60711/500000)⟩, ⟨469, true, (138977/500000)⟩, ⟨467, true, (182713/1000000)⟩, ⟨146, true, (563/2500)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [77, 88, 48, 67, 27, 38], ⟨679, true, (56593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [78, 89, 49, 68, 27, 21], ⟨789, true, (231243/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [78, 2, 97, 47, 95, 16, 83], ⟨179, true, (5569/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [78, 1, 51, 42, 100, 93, 64], ⟨237, true, (30107/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [26, 9, 42, 93, 94, 91, 21], ⟨368, true, (69267/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [79, 2, 93, 55, 79], ⟨127, false, (343357/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,9, false⟩, [80, 3, 94, 56, 29, 20], ⟨479, true, (13097/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [81, 4, 95, 57, 27, 19], ⟨789, true, (231619/1000000)⟩⟩]
def state107 : List Endpoint := [⟨789, true, (231619/1000000)⟩, ⟨479, true, (13097/62500)⟩, ⟨127, false, (343357/1000000)⟩, ⟨368, true, (69267/500000)⟩, ⟨237, true, (30107/250000)⟩, ⟨179, true, (5569/40000)⟩, ⟨789, true, (231243/1000000)⟩, ⟨679, true, (56593/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨789, true, (231619/1000000)⟩, ⟨479, true, (13097/62500)⟩, ⟨127, false, (343357/1000000)⟩, ⟨368, true, (69267/500000)⟩, ⟨237, true, (30107/250000)⟩, ⟨179, true, (5569/40000)⟩, ⟨679, true, (56593/500000)⟩, ⟨457, true, (230357/1000000)⟩, ⟨379, true, (4799/40000)⟩, ⟨367, true, (53049/500000)⟩, ⟨357, true, (2739/12500)⟩, ⟨167, true, (60711/500000)⟩, ⟨469, true, (138977/500000)⟩, ⟨467, true, (182713/1000000)⟩, ⟨146, true, (563/2500)⟩, ⟨345, false, (97619/200000)⟩, ⟨145, false, (513433/1000000)⟩, ⟨134, false, (282913/500000)⟩, ⟨158, true, (124481/250000)⟩, ⟨457, false, (323347/1000000)⟩, ⟨135, true, (102381/200000)⟩, ⟨134, true, (486567/1000000)⟩, ⟨125, true, (491511/1000000)⟩, ⟨124, true, (526619/1000000)⟩, ⟨58, true, (74283/125000)⟩, ⟨27, false, (179353/500000)⟩, ⟨25, true, (12761/25000)⟩, ⟨24, true, (111401/250000)⟩, ⟨168, true, (13191/100000)⟩, ⟨257, true, (181941/1000000)⟩, ⟨269, true, (112339/500000)⟩, ⟨136, true, (32971/200000)⟩, ⟨36, true, (174069/1000000)⟩, ⟨157, true, (113013/1000000)⟩, ⟨46, true, (73789/500000)⟩, ⟨47, true, (37897/200000)⟩, ⟨268, true, (13467/100000)⟩, ⟨346, true, (21263/200000)⟩, ⟨79, true, (30969/250000)⟩, ⟨127, true, (196557/1000000)⟩, ⟨267, true, (2466/15625)⟩, ⟨59, true, (104639/1000000)⟩, ⟨148, true, (169793/1000000)⟩, ⟨48, true, (21121/125000)⟩, ⟨239, true, (12017/62500)⟩, ⟨123, true, (48247/500000)⟩, ⟨18, true, (166077/1000000)⟩, ⟨347, false, (27741/62500)⟩, ⟨27, true, (235499/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 26, 27, 29, 33, 36, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 58, 62, 64, 66, 68, 69, 70, 72, 74, 75, 79, 80, 81, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [17, 14, 31, 37, 17], ⟨136, false, (234311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [48, 14, 10, 38, 72, 28, 49], ⟨26, true, (211417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [49, 15, 11, 39, 47, 25, 41], ⟨126, true, (223277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [50, 16, 12, 40, 18, 22], ⟨456, false, (331961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [20, 37, 61, 11, 31, 30, 74], ⟨27, true, (15389/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 38, 62, 12, 48, 29, 51], ⟨78, true, (15267/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [22, 39, 63, 13, 29, 28], ⟨127, true, (12809/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 40, 64, 14, 22, 24], ⟨347, false, (427201/1000000)⟩⟩]
def state108 : List Endpoint := [⟨347, false, (427201/1000000)⟩, ⟨127, true, (12809/62500)⟩, ⟨78, true, (15267/62500)⟩, ⟨27, true, (15389/62500)⟩, ⟨456, false, (331961/1000000)⟩, ⟨126, true, (223277/1000000)⟩, ⟨26, true, (211417/1000000)⟩, ⟨136, false, (234311/1000000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [24, 41, 65, 15, 29, 28], ⟨137, true, (99911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [25, 42, 66, 16, 25], ⟨457, false, (15371/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [26, 43, 67, 17, 68, 60], ⟨479, false, (327787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [27, 44, 68, 18, 53, 29], ⟨178, true, (31891/250000)⟩⟩, ⟨.polynomial 107, [10, 46, 75], ⟨24, true, (90399/200000)⟩⟩, ⟨.polynomial 45, [8, 82, 42], ⟨25, true, (104233/200000)⟩⟩, ⟨.polynomial 0, [12, 80, 50], ⟨28, true, (439087/1000000)⟩⟩, ⟨.polynomial 1, [10, 53, 77], ⟨29, true, (4631/10000)⟩⟩]
def state109 : List Endpoint := [⟨29, true, (4631/10000)⟩, ⟨28, true, (439087/1000000)⟩, ⟨25, true, (104233/200000)⟩, ⟨24, true, (90399/200000)⟩, ⟨178, true, (31891/250000)⟩, ⟨479, false, (327787/1000000)⟩, ⟨457, false, (15371/50000)⟩, ⟨137, true, (99911/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 46, [48, 82, 19], ⟨38, true, (405603/1000000)⟩⟩, ⟨.polynomial 48, [52, 86, 24], ⟨45, true, (256421/500000)⟩⟩, ⟨.polynomial 87, [81, 15, 32], ⟨124, true, (541477/1000000)⟩⟩, ⟨.polynomial 55, [82, 59, 32], ⟨247, true, (433537/1000000)⟩⟩, ⟨.polynomial 56, [83, 50, 32], ⟨249, true, (37227/62500)⟩⟩, ⟨.polynomial 57, [18, 57, 49], ⟨128, true, (489857/1000000)⟩⟩, ⟨.polynomial 2, [15, 84, 27], ⟨129, true, (437169/1000000)⟩⟩, ⟨.polynomial 108, [60, 54, 37], ⟨134, true, (49637/100000)⟩⟩]
def state110 : List Endpoint := [⟨134, true, (49637/100000)⟩, ⟨129, true, (437169/1000000)⟩, ⟨128, true, (489857/1000000)⟩, ⟨249, true, (37227/62500)⟩, ⟨247, true, (433537/1000000)⟩, ⟨124, true, (541477/1000000)⟩, ⟨45, true, (256421/500000)⟩, ⟨38, true, (405603/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 59, [61, 33, 37], ⟨347, true, (197563/500000)⟩⟩, ⟨.polynomial 59, [17, 34, 38], ⟨346, false, (13839/100000)⟩⟩, ⟨.polynomial 59, [18, 63, 35], ⟨467, false, (53697/250000)⟩⟩, ⟨.polynomial 60, [64, 87, 39], ⟨349, true, (477269/1000000)⟩⟩, ⟨.polynomial 147, [59, 31, 56], ⟨138, true, (435299/1000000)⟩⟩, ⟨.polynomial 61, [20, 37, 34], ⟨139, true, (229511/500000)⟩⟩, ⟨.polynomial 63, [37, 87, 63], ⟨145, true, (43637/100000)⟩⟩, ⟨.polynomial 64, [88, 32, 36], ⟨149, true, (441777/1000000)⟩⟩]
def state111 : List Endpoint := [⟨149, true, (441777/1000000)⟩, ⟨145, true, (43637/100000)⟩, ⟨139, true, (229511/500000)⟩, ⟨138, true, (435299/1000000)⟩, ⟨349, true, (477269/1000000)⟩, ⟨467, false, (53697/250000)⟩, ⟨346, false, (13839/100000)⟩, ⟨347, true, (197563/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨149, true, (441777/1000000)⟩, ⟨145, true, (43637/100000)⟩, ⟨139, true, (229511/500000)⟩, ⟨138, true, (435299/1000000)⟩, ⟨349, true, (477269/1000000)⟩, ⟨467, false, (53697/250000)⟩, ⟨346, false, (13839/100000)⟩, ⟨347, true, (197563/500000)⟩, ⟨134, true, (49637/100000)⟩, ⟨129, true, (437169/1000000)⟩, ⟨128, true, (489857/1000000)⟩, ⟨249, true, (37227/62500)⟩, ⟨247, true, (433537/1000000)⟩, ⟨124, true, (541477/1000000)⟩, ⟨45, true, (256421/500000)⟩, ⟨38, true, (405603/1000000)⟩, ⟨29, true, (4631/10000)⟩, ⟨28, true, (439087/1000000)⟩, ⟨25, true, (104233/200000)⟩, ⟨24, true, (90399/200000)⟩, ⟨178, true, (31891/250000)⟩, ⟨479, false, (327787/1000000)⟩, ⟨457, false, (15371/50000)⟩, ⟨137, true, (99911/500000)⟩, ⟨347, false, (427201/1000000)⟩, ⟨78, true, (15267/62500)⟩, ⟨456, false, (331961/1000000)⟩, ⟨136, false, (234311/1000000)⟩, ⟨789, true, (231619/1000000)⟩, ⟨127, false, (343357/1000000)⟩, ⟨368, true, (69267/500000)⟩, ⟨237, true, (30107/250000)⟩, ⟨179, true, (5569/40000)⟩, ⟨679, true, (56593/500000)⟩, ⟨457, true, (230357/1000000)⟩, ⟨367, true, (53049/500000)⟩, ⟨357, true, (2739/12500)⟩, ⟨167, true, (60711/500000)⟩, ⟨467, true, (182713/1000000)⟩, ⟨146, true, (563/2500)⟩, ⟨145, false, (513433/1000000)⟩, ⟨134, false, (282913/500000)⟩, ⟨27, false, (179353/500000)⟩, ⟨157, true, (113013/1000000)⟩, ⟨46, true, (73789/500000)⟩, ⟨47, true, (37897/200000)⟩, ⟨346, true, (21263/200000)⟩, ⟨59, true, (104639/1000000)⟩, ⟨239, true, (12017/62500)⟩, ⟨378, false, (51451/100000)⟩, ⟨289, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 32, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 48, 49, 57, 65, 66, 67, 69, 73, 76, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 65, [37, 32, 33], ⟨169, true, (373833/1000000)⟩⟩, ⟨.polynomial 102, [21, 33, 29], ⟨189, true, (62301/125000)⟩⟩, ⟨.polynomial 116, [20, 68, 71, 49, 53], ⟨15, true, (50557/500000)⟩⟩, ⟨.polynomial 89, [72, 28, 20, 70, 45], ⟨18, true, (177171/1000000)⟩⟩, ⟨.polynomial 128, [74, 13, 73, 52, 55], ⟨123, true, (50851/500000)⟩⟩, ⟨.polynomial 148, [36, 65, 68, 12, 54], ⟨234, true, (23297/250000)⟩⟩, ⟨.polynomial 149, [1, 41, 70, 29, 33], ⟨237, true, (62681/500000)⟩⟩, ⟨.polynomial 150, [15, 42, 53, 30, 31], ⟨136, true, (34601/200000)⟩⟩]
def state112 : List Endpoint := [⟨136, true, (34601/200000)⟩, ⟨237, true, (62681/500000)⟩, ⟨234, true, (23297/250000)⟩, ⟨123, true, (50851/500000)⟩, ⟨18, true, (177171/1000000)⟩, ⟨15, true, (50557/500000)⟩, ⟨189, true, (62301/125000)⟩, ⟨169, true, (373833/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 132, [22, 63, 52, 66, 34], ⟨48, true, (92509/500000)⟩⟩, ⟨.polynomial 129, [10, 64, 67, 48, 35], ⟨148, true, (185341/1000000)⟩⟩, ⟨.polynomial 118, [24, 64, 7, 67, 50], ⟨59, true, (13901/125000)⟩⟩, ⟨.polynomial 5, [80, 67, 78, 24, 40], ⟨14, true, (171851/1000000)⟩⟩, ⟨.polynomial 151, [76, 51, 74, 4, 18], ⟨126, true, (267599/1000000)⟩⟩, ⟨.polynomial 130, [77, 51, 75, 48, 19], ⟨267, true, (48521/250000)⟩⟩, ⟨.polynomial 152, [78, 69, 76, 44, 20], ⟨268, true, (77797/500000)⟩⟩, ⟨.polynomial 153, [79, 14, 2, 74, 42], ⟨269, true, (254589/1000000)⟩⟩]
def state113 : List Endpoint := [⟨269, true, (254589/1000000)⟩, ⟨268, true, (77797/500000)⟩, ⟨267, true, (48521/250000)⟩, ⟨126, true, (267599/1000000)⟩, ⟨14, true, (171851/1000000)⟩, ⟨59, true, (13901/125000)⟩, ⟨148, true, (185341/1000000)⟩, ⟨48, true, (92509/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 154, [61, 52, 84, 23, 38], ⟨37, true, (254591/1000000)⟩⟩, ⟨.polynomial 155, [29, 70, 78, 51, 38], ⟨257, true, (4709/25000)⟩⟩, ⟨.polynomial 135, [25, 61, 54, 74, 40], ⟨137, true, (105771/500000)⟩⟩, ⟨.polynomial 69, [30, 72, 80, 76, 40], ⟨259, true, (195379/1000000)⟩⟩, ⟨.polynomial 156, [10, 3, 23, 65, 80, 87, 61], ⟨78, true, (61113/250000)⟩⟩, ⟨.polynomial 105, [15, 86, 83, 36, 85, 12, 73], ⟨346, true, (55243/500000)⟩⟩, ⟨.polynomial 157, [84, 1, 8, 13, 34, 87, 27], ⟨28, true, (230371/500000)⟩⟩, ⟨.polynomial 158, [23, 38, 25, 14, 27, 19, 64], ⟨89, true, (616217/1000000)⟩⟩]
def state114 : List Endpoint := [⟨89, true, (616217/1000000)⟩, ⟨28, true, (230371/500000)⟩, ⟨346, true, (55243/500000)⟩, ⟨78, true, (61113/250000)⟩, ⟨259, true, (195379/1000000)⟩, ⟨137, true, (105771/500000)⟩, ⟨257, true, (4709/25000)⟩, ⟨37, true, (254591/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨89, true, (616217/1000000)⟩, ⟨28, true, (230371/500000)⟩, ⟨346, true, (55243/500000)⟩, ⟨259, true, (195379/1000000)⟩, ⟨137, true, (105771/500000)⟩, ⟨257, true, (4709/25000)⟩, ⟨37, true, (254591/1000000)⟩, ⟨269, true, (254589/1000000)⟩, ⟨268, true, (77797/500000)⟩, ⟨126, true, (267599/1000000)⟩, ⟨14, true, (171851/1000000)⟩, ⟨59, true, (13901/125000)⟩, ⟨148, true, (185341/1000000)⟩, ⟨48, true, (92509/500000)⟩, ⟨237, true, (62681/500000)⟩, ⟨15, true, (50557/500000)⟩, ⟨189, true, (62301/125000)⟩, ⟨149, true, (441777/1000000)⟩, ⟨129, true, (437169/1000000)⟩, ⟨128, true, (489857/1000000)⟩, ⟨249, true, (37227/62500)⟩, ⟨124, true, (541477/1000000)⟩, ⟨45, true, (256421/500000)⟩, ⟨29, true, (4631/10000)⟩, ⟨25, true, (104233/200000)⟩, ⟨24, true, (90399/200000)⟩, ⟨347, false, (427201/1000000)⟩, ⟨368, true, (69267/500000)⟩, ⟨367, true, (53049/500000)⟩, ⟨146, true, (563/2500)⟩, ⟨145, false, (513433/1000000)⟩, ⟨47, true, (37897/200000)⟩, ⟨289, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 21, 22, 24, 33, 34, 35, 37, 38, 40, 42, 43, 48, 54, 59, 63, 64, 69, 74, 75, 76, 77, 79, 80, 83, 85, 86, 88, 89, 91, 92] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.polynomial 139, [22, 39, 44, 20, 31, 3, 33], ⟨457, true, (121711/500000)⟩⟩, ⟨.polynomial 140, [37, 24, 43, 21, 14, 8, 33], ⟨46, true, (166077/1000000)⟩⟩, ⟨.polynomial 141, [17, 41, 45, 5, 46, 20, 35], ⟨157, true, (118541/1000000)⟩⟩, ⟨.polynomial 71, [4, 41, 3, 44, 26, 30, 35], ⟨36, true, (37493/200000)⟩⟩, ⟨.polynomial 106, [23, 42, 20, 45, 22, 31, 36], ⟨136, true, (43489/250000)⟩⟩, ⟨.polynomial 159, [30, 33, 45, 11, 3, 19, 31], ⟨26, true, (108207/500000)⟩⟩, ⟨.polynomial 20, [30, 43, 11, 16, 50, 27, 36], ⟨27, true, (127763/500000)⟩⟩, ⟨.polynomial 160, [51, 24, 42, 17, 18, 44, 37], ⟨79, true, (32823/250000)⟩⟩]
def state115 : List Endpoint := [⟨79, true, (32823/250000)⟩, ⟨27, true, (127763/500000)⟩, ⟨26, true, (108207/500000)⟩, ⟨136, true, (43489/250000)⟩, ⟨36, true, (37493/200000)⟩, ⟨157, true, (118541/1000000)⟩, ⟨46, true, (166077/1000000)⟩, ⟨457, true, (121711/500000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 144, [48, 17, 37], ⟨124, true, (585799/1000000)⟩⟩, ⟨.polynomial 38, [8, 46, 6], ⟨145, true, (454963/1000000)⟩⟩, ⟨.polynomial 44, [0], ⟨134, false, (545037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [45, 19, 53, 5, 21, 2, 23], ⟨146, true, (243807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [45, 51, 4, 5, 8, 53, 50], ⟨367, true, (108263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,7, false⟩, [2, 1, 8, 15, 39, 17], ⟨367, false, (1666/15625)⟩⟩]
def state116 : List Endpoint := [⟨367, false, (1666/15625)⟩, ⟨367, true, (108263/1000000)⟩, ⟨146, true, (243807/1000000)⟩, ⟨134, false, (545037/1000000)⟩, ⟨145, true, (454963/1000000)⟩, ⟨124, true, (585799/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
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
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 1) (u := 0) (low := (108263/1000000)) (high := (1666/15625))
    hstate116 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmppmm
