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

/-! The scalar contradiction of the CR/SH route Rpmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmppmp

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

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (5,2,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb10 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb22 := (Bracket.fact (5,2,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (3,5,7) true) :=
    Plucker.infer_sound (p := ⟨3,0,5,7,9⟩) ht22
      (by decide : Plucker.infer ⟨3,0,5,7,9⟩ tb22 = some (Bracket.fact (3,5,7) true))
  let tb23 := (Bracket.fact (3,5,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (1,[469, 28]), (-1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 5 0 2 6 8
def clause : Clause := [[(-1,[26, 458]), (-1,[268, 45]), (-1,[68, 245]), (1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 2 4 8 9
def clause : Clause := [[(-1,[248, 169]), (-1,[489, 126]), (1,[289, 146]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(-1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (7,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,1,6,8,9⟩
def clause : Clause := [[(-1,[146, 489]), (1,[148, 469]), (-1,[149, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(1,[46, 689]), (-1,[68, 469]), (-1,[69, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C98

namespace C99
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(1,[48, 689]), (-1,[68, 489]), (-1,[89, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 9 0 4 1 7
def clause : Clause := [[(-1,[14, 679]), (-1,[147, 69]), (-1,[17, 469]), (1,[47, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (1,[678, 134]), (-1,[178, 346]), (-1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 7 9 0 2 6 8
def clause : Clause := [[(1,[26, 789]), (-1,[268, 79]), (-1,[68, 279]), (-1,[28, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    signed_clause hs C98.terms (by
      have h := p.upper_area.1
      norm_num [C98.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C99.terms (by
      have h := p.upper_area.2
      norm_num [C99.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 41, 40], ⟨689, false, (63/125)⟩⟩, ⟨.polynomial 1, [1, 35, 26], ⟨479, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [87, 50, 86, 53, 11], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [63, 53, 62, 54, 13], ⟨126, true, (28993/200000)⟩⟩, ⟨.polynomial 4, [63, 52, 61, 54, 14], ⟨268, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [62, 40, 61, 41, 17], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [53, 42, 50, 43, 12], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 7, [92, 40, 76, 67, 15], ⟨14, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (22731/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨126, true, (28993/200000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨479, false, (194791/500000)⟩, ⟨689, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 58, 74, 3, 7], ⟨26, true, (13579/125000)⟩⟩, ⟨.polynomial 9, [67, 47, 58, 54, 7], ⟨237, true, (33301/250000)⟩⟩, ⟨.polynomial 10, [73, 4, 58, 54, 12], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 11, [8, 44, 80, 67, 26], ⟨129, true, (56367/500000)⟩⟩, ⟨.polynomial 12, [68, 50, 61, 55, 25], ⟨479, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [65, 7, 61, 48, 23], ⟨589, true, (107401/1000000)⟩⟩, ⟨.polynomial 14, [74, 87, 48, 100, 72, 89, 30], ⟨127, true, (33103/250000)⟩⟩, ⟨.polynomial 15, [62, 88, 49, 98, 60, 90, 31], ⟨137, true, (38003/250000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (38003/250000)⟩, ⟨127, true, (33103/250000)⟩, ⟨589, true, (107401/1000000)⟩, ⟨479, true, (120173/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨237, true, (33301/250000)⟩, ⟨26, true, (13579/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 82, 10, 7, 72, 83, 23], ⟨46, true, (30277/250000)⟩⟩, ⟨.polynomial 17, [76, 81, 67, 93, 73, 84, 37], ⟨469, true, (50573/250000)⟩⟩, ⟨.polynomial 18, [92, 7, 85, 79, 90, 77, 40], ⟨568, true, (118811/1000000)⟩⟩, ⟨.polynomial 19, [86, 75, 83, 78, 85, 8, 41], ⟨689, true, (87373/500000)⟩⟩, ⟨.polynomial 20, [47, 76, 52, 8, 13, 70, 27], ⟨146, true, (7611/62500)⟩⟩, ⟨.polynomial 21, [74, 59, 7, 11, 73, 60, 28], ⟨357, true, (67367/500000)⟩⟩, ⟨.polynomial 22, [17, 101, 89, 84, 106, 62, 24], ⟨26, true, (116953/1000000)⟩⟩, ⟨.polynomial 23, [0, 59, 18, 101, 90, 84, 43], ⟨456, true, (114019/1000000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (114019/1000000)⟩, ⟨26, true, (116953/1000000)⟩, ⟨357, true, (67367/500000)⟩, ⟨146, true, (7611/62500)⟩, ⟨689, true, (87373/500000)⟩, ⟨568, true, (118811/1000000)⟩, ⟨469, true, (50573/250000)⟩, ⟨46, true, (30277/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [110, 58, 78, 16, 97, 84, 25], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 25, [108, 59, 3, 17, 98, 72, 26], ⟨37, true, (32751/200000)⟩⟩, ⟨.polynomial 26, [64, 86, 75, 73, 88, 60, 26], ⟨237, true, (18223/100000)⟩⟩, ⟨.polynomial 27, [50, 87, 76, 6, 77, 61, 27], ⟨267, true, (133331/1000000)⟩⟩, ⟨.polynomial 28, [17, 54, 22, 24, 84, 55, 35], ⟨146, true, (25101/200000)⟩⟩, ⟨.polynomial 29, [18, 54, 23, 14, 77, 63, 39], ⟨178, true, (50551/500000)⟩⟩, ⟨.polynomial 30, [19, 53, 24, 2, 86, 54, 37], ⟨467, true, (50607/500000)⟩⟩, ⟨.polynomial 31, [118, 54, 90, 96, 14, 80, 29], ⟨26, true, (117713/1000000)⟩⟩]
def state3 : List Endpoint := [⟨26, true, (117713/1000000)⟩, ⟨467, true, (50607/500000)⟩, ⟨178, true, (50551/500000)⟩, ⟨146, true, (25101/200000)⟩, ⟨267, true, (133331/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨37, true, (32751/200000)⟩, ⟨27, true, (132019/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [92, 55, 3, 81, 91, 57, 30], ⟨126, true, (38369/250000)⟩⟩, ⟨.polynomial 33, [1, 16, 92], ⟨24, true, (331821/1000000)⟩⟩, ⟨.polynomial 34, [9, 107, 88], ⟨25, true, (318019/1000000)⟩⟩, ⟨.polynomial 35, [55, 102, 30], ⟨26, false, (379343/1000000)⟩⟩, ⟨.polynomial 35, [4, 103, 31], ⟨28, true, (9811/31250)⟩⟩, ⟨.polynomial 36, [118, 20, 83], ⟨34, true, (76777/250000)⟩⟩, ⟨.polynomial 37, [115, 103, 25], ⟨49, true, (306173/1000000)⟩⟩, ⟨.polynomial 38, [12, 88, 77], ⟨239, true, (36823/100000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (36823/100000)⟩, ⟨49, true, (306173/1000000)⟩, ⟨34, true, (76777/250000)⟩, ⟨28, true, (9811/31250)⟩, ⟨26, false, (379343/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (331821/1000000)⟩, ⟨126, true, (38369/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨239, true, (36823/100000)⟩, ⟨49, true, (306173/1000000)⟩, ⟨34, true, (76777/250000)⟩, ⟨28, true, (9811/31250)⟩, ⟨26, false, (379343/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (331821/1000000)⟩, ⟨126, true, (38369/250000)⟩, ⟨26, true, (117713/1000000)⟩, ⟨467, true, (50607/500000)⟩, ⟨178, true, (50551/500000)⟩, ⟨267, true, (133331/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨37, true, (32751/200000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨456, true, (114019/1000000)⟩, ⟨357, true, (67367/500000)⟩, ⟨689, true, (87373/500000)⟩, ⟨568, true, (118811/1000000)⟩, ⟨469, true, (50573/250000)⟩, ⟨46, true, (30277/250000)⟩, ⟨137, true, (38003/250000)⟩, ⟨589, true, (107401/1000000)⟩, ⟨479, true, (120173/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 84, 86, 87, 88, 89, 92, 94, 95, 96, 99, 100, 103, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 118, 120, 121, 122, 123, 125, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [77, 75, 15], ⟨245, true, (300019/1000000)⟩⟩, ⟨.polynomial 40, [78, 12, 10], ⟨247, true, (65509/200000)⟩⟩, ⟨.polynomial 41, [77, 30, 20], ⟨258, true, (6301/20000)⟩⟩, ⟨.polynomial 42, [14, 31, 55], ⟨278, true, (32957/100000)⟩⟩, ⟨.polynomial 43, [15, 76, 55], ⟨269, true, (319331/1000000)⟩⟩, ⟨.polynomial 44, [74, 71, 24], ⟨349, true, (97073/250000)⟩⟩, ⟨.polynomial 45, [4, 56], ⟨47, true, (5331/50000)⟩⟩, ⟨.polynomial 46, [3, 55], ⟨78, true, (7207/50000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (7207/50000)⟩, ⟨47, true, (5331/50000)⟩, ⟨349, true, (97073/250000)⟩, ⟨269, true, (319331/1000000)⟩, ⟨278, true, (32957/100000)⟩, ⟨258, true, (6301/20000)⟩, ⟨247, true, (65509/200000)⟩, ⟨245, true, (300019/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [58, 85, 28, 16, 57, 52], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 86, 29, 17, 100, 88, 77], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [59, 84, 97, 24, 60, 50], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 85, 98, 25, 100, 35, 73], ⟨478, true, (94999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 40, 94, 20, 102, 11, 74], ⟨456, true, (159811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 41, 95, 21, 38, 91, 39], ⟨146, true, (81933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 42, 96, 22, 7, 12, 2], ⟨467, true, (134657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [63, 43, 97, 23, 16, 91, 42], ⟨469, true, (118479/500000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (118479/500000)⟩, ⟨467, true, (134657/1000000)⟩, ⟨146, true, (81933/500000)⟩, ⟨456, true, (159811/1000000)⟩, ⟨478, true, (94999/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [62, 32, 103, 29, 61, 49], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 7, 99, 109, 102, 38, 27], ⟨167, true, (103843/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [61, 41, 98, 11, 100, 77, 35], ⟨678, true, (12923/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 75, 102, 106, 103, 76, 72], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [61, 84, 92, 32, 96, 14], ⟨479, true, (133671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [60, 7, 28, 98, 58, 50], ⟨169, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [11, 7, 33, 99, 101, 90, 87], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [12, 8, 34, 100, 96, 84, 78], ⟨569, true, (134953/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (134953/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨479, true, (133671/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨678, true, (12923/125000)⟩, ⟨167, true, (103843/1000000)⟩, ⟨378, false, (51451/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 8, 19, 101, 119, 49, 108], ⟨16, true, (4021/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 9, 20, 102, 49, 96], ⟨268, true, (112923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [64, 10, 21, 103, 64], ⟨269, false, (546537/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [65, 11, 22, 104, 63, 54], ⟨689, false, (212759/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 7, 100, 26, 123, 53, 112], ⟨17, true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [2, 80, 101, 40, 33, 76], ⟨27, false, (55531/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [3, 81, 102, 41, 29, 17, 91], ⟨457, true, (27919/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [4, 82, 103, 42, 107, 15], ⟨479, true, (158413/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (158413/1000000)⟩, ⟨457, true, (27919/200000)⟩, ⟨27, false, (55531/125000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨689, false, (212759/500000)⟩, ⟨269, false, (546537/1000000)⟩, ⟨268, true, (112923/1000000)⟩, ⟨16, true, (4021/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (158413/1000000)⟩, ⟨457, true, (27919/200000)⟩, ⟨27, false, (55531/125000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨689, false, (212759/500000)⟩, ⟨269, false, (546537/1000000)⟩, ⟨268, true, (112923/1000000)⟩, ⟨16, true, (4021/40000)⟩, ⟨569, true, (134953/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨179, true, (60987/500000)⟩, ⟨678, true, (12923/125000)⟩, ⟨167, true, (103843/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨469, true, (118479/500000)⟩, ⟨467, true, (134657/1000000)⟩, ⟨146, true, (81933/500000)⟩, ⟨456, true, (159811/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨78, true, (7207/50000)⟩, ⟨47, true, (5331/50000)⟩, ⟨269, true, (319331/1000000)⟩, ⟨258, true, (6301/20000)⟩, ⟨239, true, (36823/100000)⟩, ⟨34, true, (76777/250000)⟩, ⟨28, true, (9811/31250)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (331821/1000000)⟩, ⟨267, true, (133331/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨357, true, (67367/500000)⟩, ⟨689, true, (87373/500000)⟩, ⟨568, true, (118811/1000000)⟩, ⟨46, true, (30277/250000)⟩, ⟨137, true, (38003/250000)⟩, ⟨589, true, (107401/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 29, 32, 34, 35, 37, 38, 43, 44, 48, 49, 50, 52, 53, 54, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 79, 80, 82, 83, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [5, 58, 75, 30, 24, 34, 37], ⟨578, true, (36169/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 59, 76, 31, 75, 34], ⟨789, true, (147827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 64, 38, 34, 95, 30, 94], ⟨27, true, (5281/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [17, 15, 12, 73, 96, 0, 30], ⟨26, true, (142189/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 66, 68, 5, 33, 32, 96], ⟨27, true, (33589/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 67, 69, 6, 31, 96, 95], ⟨37, true, (181143/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [47, 17, 6, 70, 41, 13, 90], ⟨67, true, (33431/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [48, 18, 7, 71, 48], ⟨479, false, (11269/31250)⟩⟩]
def state9 : List Endpoint := [⟨479, false, (11269/31250)⟩, ⟨67, true, (33431/250000)⟩, ⟨37, true, (181143/1000000)⟩, ⟨27, true, (33589/200000)⟩, ⟨26, true, (142189/1000000)⟩, ⟨27, true, (5281/40000)⟩, ⟨789, true, (147827/1000000)⟩, ⟨578, true, (36169/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 19, 8, 72, 71, 67, 41], ⟨678, true, (3319/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [19, 67, 20, 22, 76, 27, 74], ⟨457, true, (142459/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [20, 68, 21, 23, 49, 73, 50], ⟨478, true, (99371/1000000)⟩⟩, ⟨.polynomial 47, [7, 46, 91], ⟨24, true, (356297/1000000)⟩⟩, ⟨.polynomial 48, [7, 100, 89], ⟨25, true, (70789/200000)⟩⟩, ⟨.polynomial 49, [9, 98, 19], ⟨28, true, (21757/62500)⟩⟩, ⟨.polynomial 49, [70, 99, 20], ⟨26, false, (369659/1000000)⟩⟩, ⟨.polynomial 50, [9, 98, 83], ⟨39, true, (367143/1000000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (367143/1000000)⟩, ⟨26, false, (369659/1000000)⟩, ⟨28, true, (21757/62500)⟩, ⟨25, true, (70789/200000)⟩, ⟨24, true, (356297/1000000)⟩, ⟨478, true, (99371/1000000)⟩, ⟨457, true, (142459/1000000)⟩, ⟨678, true, (3319/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 51, [38, 104, 6], ⟨45, true, (342079/1000000)⟩⟩, ⟨.polynomial 52, [10, 100, 75], ⟨69, true, (79931/250000)⟩⟩, ⟨.polynomial 53, [39, 101, 16], ⟨89, true, (384967/1000000)⟩⟩, ⟨.polynomial 54, [99, 97, 37], ⟨245, true, (345811/1000000)⟩⟩, ⟨.polynomial 55, [100, 50, 36], ⟨247, true, (90247/250000)⟩⟩, ⟨.polynomial 56, [99, 27, 55], ⟨258, true, (162367/500000)⟩⟩, ⟨.polynomial 57, [94, 92, 38], ⟨347, true, (320657/1000000)⟩⟩, ⟨.polynomial 58, [95, 92, 38], ⟨349, true, (211479/500000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (211479/500000)⟩, ⟨347, true, (320657/1000000)⟩, ⟨258, true, (162367/500000)⟩, ⟨247, true, (90247/250000)⟩, ⟨245, true, (345811/1000000)⟩, ⟨89, true, (384967/1000000)⟩, ⟨69, true, (79931/250000)⟩, ⟨45, true, (342079/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [94, 33, 15], ⟨378, true, (160591/500000)⟩⟩, ⟨.polynomial 0, [34, 94, 58], ⟨389, true, (9743/25000)⟩⟩, ⟨.polynomial 60, [16, 90, 88], ⟨145, true, (328459/1000000)⟩⟩, ⟨.polynomial 1, [91, 27, 38], ⟨149, true, (373387/1000000)⟩⟩, ⟨.polynomial 61, [110, 107, 53, 66, 76], ⟨234, true, (118939/1000000)⟩⟩, ⟨.polynomial 5, [67, 94, 108, 95, 80], ⟨489, true, (108073/1000000)⟩⟩, ⟨.polynomial 6, [103, 96, 101, 3, 77], ⟨148, true, (60823/500000)⟩⟩, ⟨.polynomial 7, [123, 3, 117, 112, 80], ⟨14, true, (25781/200000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (25781/200000)⟩, ⟨148, true, (60823/500000)⟩, ⟨489, true, (108073/1000000)⟩, ⟨234, true, (118939/1000000)⟩, ⟨149, true, (373387/1000000)⟩, ⟨145, true, (328459/1000000)⟩, ⟨389, true, (9743/25000)⟩, ⟨378, true, (160591/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨14, true, (25781/200000)⟩, ⟨148, true, (60823/500000)⟩, ⟨489, true, (108073/1000000)⟩, ⟨234, true, (118939/1000000)⟩, ⟨149, true, (373387/1000000)⟩, ⟨145, true, (328459/1000000)⟩, ⟨389, true, (9743/25000)⟩, ⟨378, true, (160591/500000)⟩, ⟨349, true, (211479/500000)⟩, ⟨347, true, (320657/1000000)⟩, ⟨258, true, (162367/500000)⟩, ⟨247, true, (90247/250000)⟩, ⟨245, true, (345811/1000000)⟩, ⟨89, true, (384967/1000000)⟩, ⟨69, true, (79931/250000)⟩, ⟨45, true, (342079/1000000)⟩, ⟨39, true, (367143/1000000)⟩, ⟨26, false, (369659/1000000)⟩, ⟨28, true, (21757/62500)⟩, ⟨25, true, (70789/200000)⟩, ⟨24, true, (356297/1000000)⟩, ⟨478, true, (99371/1000000)⟩, ⟨457, true, (142459/1000000)⟩, ⟨678, true, (3319/31250)⟩, ⟨479, false, (11269/31250)⟩, ⟨67, true, (33431/250000)⟩, ⟨37, true, (181143/1000000)⟩, ⟨27, true, (33589/200000)⟩, ⟨578, true, (36169/250000)⟩, ⟨479, true, (158413/1000000)⟩, ⟨27, false, (55531/125000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨689, false, (212759/500000)⟩, ⟨268, true, (112923/1000000)⟩, ⟨569, true, (134953/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨179, true, (60987/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨469, true, (118479/500000)⟩, ⟨467, true, (134657/1000000)⟩, ⟨146, true, (81933/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨269, true, (319331/1000000)⟩, ⟨239, true, (36823/100000)⟩, ⟨237, true, (18223/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 34, 35, 36, 38, 40, 42, 43, 46, 47, 48, 49, 51, 52, 55, 57, 63, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [85, 43, 14, 33, 32], ⟨26, true, (154639/1000000)⟩⟩, ⟨.polynomial 10, [85, 3, 77, 75, 49], ⟨248, true, (21621/200000)⟩⟩, ⟨.polynomial 13, [80, 4, 78, 71, 56], ⟨589, true, (108037/1000000)⟩⟩, ⟨.polynomial 14, [86, 91, 71, 22, 14, 92, 61], ⟨127, true, (38391/250000)⟩⟩, ⟨.polynomial 15, [79, 92, 72, 95, 13, 93, 62], ⟨137, true, (157627/1000000)⟩⟩, ⟨.polynomial 16, [3, 19, 7, 4, 86, 90, 57], ⟨46, true, (132137/1000000)⟩⟩, ⟨.polynomial 62, [78, 26, 20, 9, 22, 88, 60], ⟨36, true, (60073/500000)⟩⟩, ⟨.polynomial 19, [92, 88, 20, 89, 21, 5, 68], ⟨689, true, (97759/500000)⟩⟩]
def state13 : List Endpoint := [⟨689, true, (97759/500000)⟩, ⟨36, true, (60073/500000)⟩, ⟨46, true, (132137/1000000)⟩, ⟨137, true, (157627/1000000)⟩, ⟨127, true, (38391/250000)⟩, ⟨589, true, (108037/1000000)⟩, ⟨248, true, (21621/200000)⟩, ⟨26, true, (154639/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [18, 79, 5, 53, 86, 15, 60], ⟨357, true, (79577/500000)⟩⟩, ⟨.polynomial 22, [42, 25, 94, 53, 27, 81, 57], ⟨26, true, (31327/200000)⟩⟩, ⟨.polynomial 63, [10, 81, 78, 26, 41, 18, 59], ⟨47, true, (125209/1000000)⟩⟩, ⟨.polynomial 64, [99, 15, 75, 11, 98, 79, 58], ⟨79, true, (12023/125000)⟩⟩, ⟨.polynomial 26, [83, 95, 89, 87, 56, 80, 58], ⟨237, true, (24581/125000)⟩⟩, ⟨.polynomial 27, [75, 96, 90, 53, 56, 81, 59], ⟨267, true, (18331/125000)⟩⟩, ⟨.polynomial 65, [76, 19, 78, 54, 48, 82, 60], ⟨567, true, (12669/125000)⟩⟩, ⟨.polynomial 66, [99, 53, 21, 97, 59, 82, 67], ⟨346, true, (26391/250000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (26391/250000)⟩, ⟨567, true, (12669/125000)⟩, ⟨267, true, (18331/125000)⟩, ⟨237, true, (24581/125000)⟩, ⟨79, true, (12023/125000)⟩, ⟨47, true, (125209/1000000)⟩, ⟨26, true, (31327/200000)⟩, ⟨357, true, (79577/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [14, 52, 18, 12, 92, 84, 70], ⟨178, true, (21523/200000)⟩⟩, ⟨.polynomial 67, [29, 102, 32, 50, 36, 84, 78], ⟨568, true, (75149/500000)⟩⟩, ⟨.polynomial 32, [101, 80, 58, 95, 100, 54, 42], ⟨126, true, (91587/500000)⟩⟩, ⟨.polynomial 33, [9, 13, 101], ⟨24, true, (95443/250000)⟩⟩, ⟨.polynomial 35, [10, 105, 53], ⟨28, true, (181279/500000)⟩⟩, ⟨.polynomial 36, [14, 15, 5], ⟨34, true, (357847/1000000)⟩⟩, ⟨.polynomial 68, [48, 10, 93], ⟨39, true, (370327/1000000)⟩⟩, ⟨.polynomial 69, [12, 111, 45], ⟨45, true, (90167/250000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (90167/250000)⟩, ⟨39, true, (370327/1000000)⟩, ⟨34, true, (357847/1000000)⟩, ⟨28, true, (181279/500000)⟩, ⟨24, true, (95443/250000)⟩, ⟨126, true, (91587/500000)⟩, ⟨568, true, (75149/500000)⟩, ⟨178, true, (21523/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [13, 12, 53], ⟨49, true, (189903/500000)⟩⟩, ⟨.polynomial 70, [50, 13, 87], ⟨69, true, (80727/250000)⟩⟩, ⟨.polynomial 38, [13, 103, 97], ⟨239, true, (47831/125000)⟩⟩, ⟨.polynomial 71, [109, 8, 67], ⟨124, true, (11001/25000)⟩⟩, ⟨.polynomial 40, [110, 14, 67], ⟨247, true, (74861/200000)⟩⟩, ⟨.polynomial 42, [15, 62, 52], ⟨278, true, (365779/1000000)⟩⟩, ⟨.polynomial 43, [16, 107, 92], ⟨269, true, (41581/125000)⟩⟩, ⟨.polynomial 72, [97, 59, 14], ⟨158, true, (345291/1000000)⟩⟩]
def state16 : List Endpoint := [⟨158, true, (345291/1000000)⟩, ⟨269, true, (41581/125000)⟩, ⟨278, true, (365779/1000000)⟩, ⟨247, true, (74861/200000)⟩, ⟨124, true, (11001/25000)⟩, ⟨239, true, (47831/125000)⟩, ⟨69, true, (80727/250000)⟩, ⟨49, true, (189903/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [2, 92], ⟨78, true, (19997/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 66, 118, 23, 9, 45, 103], ⟨456, true, (186361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 67, 119, 24, 34, 6, 35], ⟨146, true, (87257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 68, 120, 25, 24, 6, 56], ⟨467, true, (74431/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [96, 69, 121, 26, 11, 117, 38], ⟨469, true, (51211/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [97, 70, 122, 27, 68, 33, 20], ⟨167, true, (108003/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [96, 60, 126, 27, 124, 42, 103], ⟨179, true, (130791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [96, 68, 27, 28, 124, 106, 31], ⟨678, true, (108293/1000000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (108293/1000000)⟩, ⟨179, true, (130791/1000000)⟩, ⟨167, true, (108003/1000000)⟩, ⟨469, true, (51211/200000)⟩, ⟨467, true, (74431/500000)⟩, ⟨146, true, (87257/500000)⟩, ⟨456, true, (186361/1000000)⟩, ⟨78, true, (19997/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (108293/1000000)⟩, ⟨179, true, (130791/1000000)⟩, ⟨167, true, (108003/1000000)⟩, ⟨469, true, (51211/200000)⟩, ⟨467, true, (74431/500000)⟩, ⟨146, true, (87257/500000)⟩, ⟨456, true, (186361/1000000)⟩, ⟨78, true, (19997/125000)⟩, ⟨158, true, (345291/1000000)⟩, ⟨269, true, (41581/125000)⟩, ⟨247, true, (74861/200000)⟩, ⟨239, true, (47831/125000)⟩, ⟨69, true, (80727/250000)⟩, ⟨39, true, (370327/1000000)⟩, ⟨34, true, (357847/1000000)⟩, ⟨28, true, (181279/500000)⟩, ⟨24, true, (95443/250000)⟩, ⟨126, true, (91587/500000)⟩, ⟨568, true, (75149/500000)⟩, ⟨178, true, (21523/200000)⟩, ⟨346, true, (26391/250000)⟩, ⟨567, true, (12669/125000)⟩, ⟨267, true, (18331/125000)⟩, ⟨237, true, (24581/125000)⟩, ⟨79, true, (12023/125000)⟩, ⟨47, true, (125209/1000000)⟩, ⟨357, true, (79577/500000)⟩, ⟨689, true, (97759/500000)⟩, ⟨36, true, (60073/500000)⟩, ⟨46, true, (132137/1000000)⟩, ⟨137, true, (157627/1000000)⟩, ⟨589, true, (108037/1000000)⟩, ⟨248, true, (21621/200000)⟩, ⟨14, true, (25781/200000)⟩, ⟨148, true, (60823/500000)⟩, ⟨489, true, (108073/1000000)⟩, ⟨145, true, (328459/1000000)⟩, ⟨378, true, (160591/500000)⟩, ⟨245, true, (345811/1000000)⟩, ⟨26, false, (369659/1000000)⟩, ⟨25, true, (70789/200000)⟩, ⟨67, true, (33431/250000)⟩, ⟨27, true, (33589/200000)⟩, ⟨479, true, (158413/1000000)⟩, ⟨27, false, (55531/125000)⟩, ⟨169, false, (51451/100000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 45, 47, 52, 57, 59, 65, 67, 69, 70, 75, 77, 81, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [48, 21, 41, 90, 61, 29], ⟨47, false, (111197/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, false⟩, [59, 7, 84, 86, 45, 0, 91], ⟨67, false, (186079/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 6, 24, 87, 88, 79, 39], ⟨368, true, (25709/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 6, 12, 88, 96, 36, 91], ⟨16, true, (53313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [61, 7, 13, 89, 36, 83], ⟨268, true, (14333/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [62, 8, 14, 90, 62], ⟨269, false, (6593/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [63, 9, 15, 91, 63], ⟨469, false, (450847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [64, 10, 16, 92, 62, 42], ⟨689, false, (409831/1000000)⟩⟩]
def state18 : List Endpoint := [⟨689, false, (409831/1000000)⟩, ⟨469, false, (450847/1000000)⟩, ⟨269, false, (6593/12500)⟩, ⟨268, true, (14333/125000)⟩, ⟨16, true, (53313/500000)⟩, ⟨368, true, (25709/200000)⟩, ⟨67, false, (186079/500000)⟩, ⟨47, false, (111197/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 51, 88, 18, 101, 41, 96], ⟨17, true, (96809/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 74, 89, 31, 48, 71], ⟨27, false, (87557/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [4, 75, 90, 32, 48, 16, 82], ⟨457, true, (77019/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [5, 76, 91, 33, 96, 4], ⟨467, false, (13773/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [6, 77, 92, 34, 96, 15], ⟨479, true, (41879/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [7, 78, 93, 35, 92, 40], ⟨789, true, (78421/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [60, 14, 11, 90, 108, 56, 29], ⟨26, true, (2507/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [65, 84, 86, 4, 31, 55, 108], ⟨27, true, (9091/50000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (9091/50000)⟩, ⟨26, true, (2507/15625)⟩, ⟨789, true, (78421/500000)⟩, ⟨479, true, (41879/250000)⟩, ⟨467, false, (13773/50000)⟩, ⟨457, true, (77019/500000)⟩, ⟨27, false, (87557/200000)⟩, ⟨17, true, (96809/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [65, 17, 3, 87, 30, 108, 29], ⟨37, true, (197991/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [66, 18, 4, 88, 46, 13, 29], ⟨67, true, (18421/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [67, 19, 5, 89, 67], ⟨479, false, (351791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 20, 6, 90, 89, 85, 46], ⟨678, true, (27391/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [65, 85, 21, 22, 56, 26, 92], ⟨457, true, (159293/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [66, 86, 22, 23, 55, 91, 56], ⟨478, true, (101341/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [67, 87, 23, 24, 30, 40, 53], ⟨578, true, (2526/15625)⟩⟩, ⟨.polynomial 47, [8, 52, 108], ⟨24, true, (77117/200000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (77117/200000)⟩, ⟨578, true, (2526/15625)⟩, ⟨478, true, (101341/1000000)⟩, ⟨457, true, (159293/1000000)⟩, ⟨678, true, (27391/250000)⟩, ⟨479, false, (351791/1000000)⟩, ⟨67, true, (18421/125000)⟩, ⟨37, true, (197991/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨24, true, (77117/200000)⟩, ⟨578, true, (2526/15625)⟩, ⟨478, true, (101341/1000000)⟩, ⟨457, true, (159293/1000000)⟩, ⟨678, true, (27391/250000)⟩, ⟨479, false, (351791/1000000)⟩, ⟨67, true, (18421/125000)⟩, ⟨37, true, (197991/1000000)⟩, ⟨27, true, (9091/50000)⟩, ⟨789, true, (78421/500000)⟩, ⟨479, true, (41879/250000)⟩, ⟨467, false, (13773/50000)⟩, ⟨27, false, (87557/200000)⟩, ⟨17, true, (96809/1000000)⟩, ⟨689, false, (409831/1000000)⟩, ⟨268, true, (14333/125000)⟩, ⟨368, true, (25709/200000)⟩, ⟨67, false, (186079/500000)⟩, ⟨179, true, (130791/1000000)⟩, ⟨167, true, (108003/1000000)⟩, ⟨469, true, (51211/200000)⟩, ⟨467, true, (74431/500000)⟩, ⟨146, true, (87257/500000)⟩, ⟨456, true, (186361/1000000)⟩, ⟨78, true, (19997/125000)⟩, ⟨269, true, (41581/125000)⟩, ⟨239, true, (47831/125000)⟩, ⟨126, true, (91587/500000)⟩, ⟨178, true, (21523/200000)⟩, ⟨346, true, (26391/250000)⟩, ⟨267, true, (18331/125000)⟩, ⟨237, true, (24581/125000)⟩, ⟨79, true, (12023/125000)⟩, ⟨47, true, (125209/1000000)⟩, ⟨357, true, (79577/500000)⟩, ⟨689, true, (97759/500000)⟩, ⟨36, true, (60073/500000)⟩, ⟨137, true, (157627/1000000)⟩, ⟨248, true, (21621/200000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 19, 21, 22, 25, 26, 27, 28, 29, 30, 31, 33, 35, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 48, [8, 82, 74], ⟨25, true, (18391/50000)⟩⟩, ⟨.polynomial 49, [56, 80, 16], ⟨26, false, (183959/500000)⟩⟩, ⟨.polynomial 73, [9, 84, 36], ⟨35, true, (90029/200000)⟩⟩, ⟨.polynomial 74, [39, 82, 19], ⟨38, true, (341691/1000000)⟩⟩, ⟨.polynomial 50, [11, 36, 70], ⟨39, true, (15487/40000)⟩⟩, ⟨.polynomial 51, [38, 87, 8], ⟨45, true, (188751/500000)⟩⟩, ⟨.polynomial 75, [88, 30, 7], ⟨58, true, (5183/12500)⟩⟩, ⟨.polynomial 52, [13, 39, 64], ⟨69, true, (42069/125000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (42069/125000)⟩, ⟨58, true, (5183/12500)⟩, ⟨45, true, (188751/500000)⟩, ⟨39, true, (15487/40000)⟩, ⟨38, true, (341691/1000000)⟩, ⟨35, true, (90029/200000)⟩, ⟨26, false, (183959/500000)⟩, ⟨25, true, (18391/50000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [32, 40, 17], ⟨89, true, (206501/500000)⟩⟩, ⟨.polynomial 54, [86, 84, 32], ⟨245, true, (372361/1000000)⟩⟩, ⟨.polynomial 76, [87, 37, 32], ⟨124, true, (7042/15625)⟩⟩, ⟨.polynomial 55, [88, 41, 32], ⟨247, true, (38851/100000)⟩⟩, ⟨.polynomial 77, [39, 27, 70], ⟨128, true, (195419/500000)⟩⟩, ⟨.polynomial 57, [42, 81, 34], ⟨347, true, (173713/500000)⟩⟩, ⟨.polynomial 58, [43, 81, 34], ⟨349, true, (454619/1000000)⟩⟩, ⟨.polynomial 78, [52, 81, 33], ⟨139, true, (190709/500000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (190709/500000)⟩, ⟨349, true, (454619/1000000)⟩, ⟨347, true, (173713/500000)⟩, ⟨128, true, (195419/500000)⟩, ⟨247, true, (38851/100000)⟩, ⟨124, true, (7042/15625)⟩, ⟨245, true, (372361/1000000)⟩, ⟨89, true, (206501/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [84, 32, 20], ⟨378, true, (331109/1000000)⟩⟩, ⟨.polynomial 0, [33, 84, 52], ⟨389, true, (417063/1000000)⟩⟩, ⟨.polynomial 60, [21, 81, 79], ⟨145, true, (345293/1000000)⟩⟩, ⟨.polynomial 1, [82, 29, 37], ⟨149, true, (391307/1000000)⟩⟩, ⟨.polynomial 79, [39, 38, 77], ⟨169, true, (165897/500000)⟩⟩, ⟨.polynomial 80, [49, 39, 30], ⟨189, true, (24703/62500)⟩⟩, ⟨.polynomial 61, [100, 98, 48, 60, 69], ⟨234, true, (120831/1000000)⟩⟩, ⟨.polynomial 5, [61, 87, 99, 88, 73], ⟨489, true, (108109/1000000)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (108109/1000000)⟩, ⟨234, true, (120831/1000000)⟩, ⟨189, true, (24703/62500)⟩, ⟨169, true, (165897/500000)⟩, ⟨149, true, (391307/1000000)⟩, ⟨145, true, (345293/1000000)⟩, ⟨389, true, (417063/1000000)⟩, ⟨378, true, (331109/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [94, 89, 93, 5, 70], ⟨148, true, (62183/500000)⟩⟩, ⟨.polynomial 7, [110, 5, 105, 14, 73], ⟨14, true, (27209/200000)⟩⟩, ⟨.polynomial 81, [111, 4, 106, 13, 74], ⟨18, true, (31753/250000)⟩⟩, ⟨.polynomial 8, [106, 52, 19, 42, 41], ⟨26, true, (169647/1000000)⟩⟩, ⟨.polynomial 82, [24, 93, 21, 97, 73], ⟨48, true, (30551/250000)⟩⟩, ⟨.polynomial 10, [107, 5, 100, 98, 72], ⟨248, true, (10811/100000)⟩⟩, ⟨.polynomial 13, [103, 6, 101, 94, 79], ⟨589, true, (108049/1000000)⟩⟩, ⟨.polynomial 14, [20, 113, 94, 30, 19, 114, 84], ⟨127, true, (32537/200000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (32537/200000)⟩, ⟨589, true, (108049/1000000)⟩, ⟨248, true, (10811/100000)⟩, ⟨48, true, (30551/250000)⟩, ⟨26, true, (169647/1000000)⟩, ⟨18, true, (31753/250000)⟩, ⟨14, true, (27209/200000)⟩, ⟨148, true, (62183/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [102, 114, 95, 29, 18, 115, 85], ⟨137, true, (82351/500000)⟩⟩, ⟨.polynomial 16, [3, 25, 9, 5, 109, 112, 80], ⟨46, true, (17009/125000)⟩⟩, ⟨.polynomial 62, [101, 34, 26, 11, 29, 111, 83], ⟨36, true, (128389/1000000)⟩⟩, ⟨.polynomial 19, [114, 111, 26, 112, 27, 5, 91], ⟨689, true, (40387/200000)⟩⟩, ⟨.polynomial 83, [15, 13, 103, 25, 20, 113, 85], ⟨136, true, (13403/100000)⟩⟩, ⟨.polynomial 84, [27, 103, 101, 68, 110, 23, 86], ⟨357, true, (42741/250000)⟩⟩, ⟨.polynomial 63, [12, 104, 101, 33, 51, 23, 82], ⟨47, true, (26861/200000)⟩⟩, ⟨.polynomial 64, [121, 19, 98, 13, 120, 102, 81], ⟨79, true, (100233/1000000)⟩⟩]
def state25 : List Endpoint := [⟨79, true, (100233/1000000)⟩, ⟨47, true, (26861/200000)⟩, ⟨357, true, (42741/250000)⟩, ⟨136, true, (13403/100000)⟩, ⟨689, true, (40387/200000)⟩, ⟨36, true, (128389/1000000)⟩, ⟨46, true, (17009/125000)⟩, ⟨137, true, (82351/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨79, true, (100233/1000000)⟩, ⟨47, true, (26861/200000)⟩, ⟨357, true, (42741/250000)⟩, ⟨136, true, (13403/100000)⟩, ⟨689, true, (40387/200000)⟩, ⟨36, true, (128389/1000000)⟩, ⟨46, true, (17009/125000)⟩, ⟨137, true, (82351/500000)⟩, ⟨127, true, (32537/200000)⟩, ⟨589, true, (108049/1000000)⟩, ⟨248, true, (10811/100000)⟩, ⟨48, true, (30551/250000)⟩, ⟨26, true, (169647/1000000)⟩, ⟨18, true, (31753/250000)⟩, ⟨14, true, (27209/200000)⟩, ⟨148, true, (62183/500000)⟩, ⟨489, true, (108109/1000000)⟩, ⟨149, true, (391307/1000000)⟩, ⟨145, true, (345293/1000000)⟩, ⟨389, true, (417063/1000000)⟩, ⟨378, true, (331109/1000000)⟩, ⟨124, true, (7042/15625)⟩, ⟨245, true, (372361/1000000)⟩, ⟨45, true, (188751/500000)⟩, ⟨26, false, (183959/500000)⟩, ⟨25, true, (18391/50000)⟩, ⟨578, true, (2526/15625)⟩, ⟨478, true, (101341/1000000)⟩, ⟨457, true, (159293/1000000)⟩, ⟨479, false, (351791/1000000)⟩, ⟨67, true, (18421/125000)⟩, ⟨37, true, (197991/1000000)⟩, ⟨789, true, (78421/500000)⟩, ⟨479, true, (41879/250000)⟩, ⟨467, false, (13773/50000)⟩, ⟨27, false, (87557/200000)⟩, ⟨17, true, (96809/1000000)⟩, ⟨268, true, (14333/125000)⟩, ⟨67, false, (186079/500000)⟩, ⟨179, true, (130791/1000000)⟩, ⟨469, true, (51211/200000)⟩, ⟨467, true, (74431/500000)⟩, ⟨146, true, (87257/500000)⟩, ⟨78, true, (19997/125000)⟩, ⟨269, true, (41581/125000)⟩, ⟨239, true, (47831/125000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 29, 30, 34, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 55, 57, 58, 60, 61, 62, 64, 65, 66, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [71, 21, 77, 75, 45, 68, 48], ⟨237, true, (101611/500000)⟩⟩, ⟨.polynomial 27, [64, 22, 78, 43, 45, 69, 49], ⟨267, true, (30953/200000)⟩⟩, ⟨.polynomial 66, [85, 42, 21, 84, 47, 69, 55], ⟨346, true, (112021/1000000)⟩⟩, ⟨.polynomial 29, [13, 42, 19, 11, 79, 71, 58], ⟨178, true, (54917/500000)⟩⟩, ⟨.polynomial 67, [26, 88, 27, 41, 29, 71, 66], ⟨568, true, (2539/15625)⟩⟩, ⟨.polynomial 85, [26, 89, 19, 42, 95, 72, 67], ⟨168, true, (95887/1000000)⟩⟩, ⟨.polynomial 32, [27, 69, 48, 83, 88, 45, 35], ⟨126, true, (39971/200000)⟩⟩, ⟨.polynomial 33, [19, 13, 89], ⟨24, true, (398719/1000000)⟩⟩]
def state26 : List Endpoint := [⟨24, true, (398719/1000000)⟩, ⟨126, true, (39971/200000)⟩, ⟨168, true, (95887/1000000)⟩, ⟨568, true, (2539/15625)⟩, ⟨178, true, (54917/500000)⟩, ⟨346, true, (112021/1000000)⟩, ⟨267, true, (30953/200000)⟩, ⟨237, true, (101611/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [13, 14, 5], ⟨34, true, (188241/500000)⟩⟩, ⟨.polynomial 68, [40, 9, 80], ⟨39, true, (48903/125000)⟩⟩, ⟨.polynomial 69, [11, 97, 38], ⟨45, true, (193299/500000)⟩⟩, ⟨.polynomial 37, [12, 11, 44], ⟨49, true, (201027/500000)⟩⟩, ⟨.polynomial 70, [42, 12, 75], ⟨69, true, (340601/1000000)⟩⟩, ⟨.polynomial 86, [56, 13, 45], ⟨89, true, (417051/1000000)⟩⟩, ⟨.polynomial 38, [13, 91, 85], ⟨239, true, (194611/500000)⟩⟩, ⟨.polynomial 71, [97, 8, 57], ⟨124, true, (467369/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (467369/1000000)⟩, ⟨239, true, (194611/500000)⟩, ⟨89, true, (417051/1000000)⟩, ⟨69, true, (340601/1000000)⟩, ⟨49, true, (201027/500000)⟩, ⟨45, true, (193299/500000)⟩, ⟨39, true, (48903/125000)⟩, ⟨34, true, (188241/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [98, 14, 57], ⟨247, true, (396627/1000000)⟩⟩, ⟨.polynomial 43, [15, 94, 80], ⟨269, true, (68153/200000)⟩⟩, ⟨.polynomial 72, [84, 44, 14], ⟨158, true, (182249/500000)⟩⟩, ⟨.polynomial 87, [53, 57], ⟨47, false, (432971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 57, 104, 32, 9, 42, 90], ⟨456, true, (98313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 58, 105, 33, 35, 5, 36], ⟨146, true, (182113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 59, 106, 34, 23, 5, 49], ⟨467, true, (77809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 60, 107, 35, 11, 104, 39], ⟨469, true, (65333/250000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (65333/250000)⟩, ⟨467, true, (77809/500000)⟩, ⟨146, true, (182113/1000000)⟩, ⟨456, true, (98313/500000)⟩, ⟨47, false, (432971/1000000)⟩, ⟨158, true, (182249/500000)⟩, ⟨269, true, (68153/200000)⟩, ⟨247, true, (396627/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 61, 108, 36, 60, 32, 20], ⟨167, true, (111291/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 53, 112, 26, 110, 42, 90], ⟨179, true, (66603/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, false⟩, [82, 5, 106, 108, 61, 6, 113], ⟨67, false, (91399/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [74, 4, 25, 109, 110, 101, 47], ⟨368, true, (32523/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [75, 5, 26, 110, 106, 97, 92], ⟨569, true, (35371/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [84, 5, 11, 111, 119, 43, 114], ⟨16, true, (21947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [85, 6, 12, 112, 40, 106], ⟨268, true, (115667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [86, 7, 13, 113, 86], ⟨269, false, (522163/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, false, (522163/1000000)⟩, ⟨268, true, (115667/1000000)⟩, ⟨16, true, (21947/200000)⟩, ⟨569, true, (35371/250000)⟩, ⟨368, true, (32523/250000)⟩, ⟨67, false, (91399/250000)⟩, ⟨179, true, (66603/500000)⟩, ⟨167, true, (111291/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨269, false, (522163/1000000)⟩, ⟨268, true, (115667/1000000)⟩, ⟨16, true, (21947/200000)⟩, ⟨569, true, (35371/250000)⟩, ⟨368, true, (32523/250000)⟩, ⟨67, false, (91399/250000)⟩, ⟨179, true, (66603/500000)⟩, ⟨167, true, (111291/1000000)⟩, ⟨469, true, (65333/250000)⟩, ⟨467, true, (77809/500000)⟩, ⟨146, true, (182113/1000000)⟩, ⟨456, true, (98313/500000)⟩, ⟨158, true, (182249/500000)⟩, ⟨269, true, (68153/200000)⟩, ⟨247, true, (396627/1000000)⟩, ⟨239, true, (194611/500000)⟩, ⟨89, true, (417051/1000000)⟩, ⟨69, true, (340601/1000000)⟩, ⟨39, true, (48903/125000)⟩, ⟨34, true, (188241/500000)⟩, ⟨24, true, (398719/1000000)⟩, ⟨126, true, (39971/200000)⟩, ⟨168, true, (95887/1000000)⟩, ⟨568, true, (2539/15625)⟩, ⟨178, true, (54917/500000)⟩, ⟨346, true, (112021/1000000)⟩, ⟨267, true, (30953/200000)⟩, ⟨79, true, (100233/1000000)⟩, ⟨47, true, (26861/200000)⟩, ⟨357, true, (42741/250000)⟩, ⟨136, true, (13403/100000)⟩, ⟨689, true, (40387/200000)⟩, ⟨36, true, (128389/1000000)⟩, ⟨46, true, (17009/125000)⟩, ⟨137, true, (82351/500000)⟩, ⟨589, true, (108049/1000000)⟩, ⟨248, true, (10811/100000)⟩, ⟨48, true, (30551/250000)⟩, ⟨18, true, (31753/250000)⟩, ⟨14, true, (27209/200000)⟩, ⟨148, true, (62183/500000)⟩, ⟨489, true, (108109/1000000)⟩, ⟨145, true, (345293/1000000)⟩, ⟨245, true, (372361/1000000)⟩, ⟨26, false, (183959/500000)⟩, ⟨25, true, (18391/50000)⟩, ⟨479, true, (41879/250000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 50, 54, 56, 57, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [56, 8, 13, 82, 56], ⟨469, false, (44273/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [57, 9, 14, 83, 55, 42], ⟨689, false, (400699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 48, 79, 16, 92, 41, 87], ⟨17, true, (97567/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 67, 80, 29, 47, 64], ⟨27, false, (218041/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [4, 68, 81, 30, 47, 15, 74], ⟨457, true, (40303/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [5, 69, 82, 31, 87, 4], ⟨467, false, (134231/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [6, 70, 83, 32, 87, 14], ⟨479, true, (170149/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [7, 71, 84, 33, 83, 38], ⟨789, true, (15957/100000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (15957/100000)⟩, ⟨479, true, (170149/1000000)⟩, ⟨467, false, (134231/500000)⟩, ⟨457, true, (40303/250000)⟩, ⟨27, false, (218041/500000)⟩, ⟨17, true, (97567/1000000)⟩, ⟨689, false, (400699/1000000)⟩, ⟨469, false, (44273/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 75, 77, 3, 28, 53, 98], ⟨27, true, (467/2500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [58, 15, 2, 78, 28, 98, 27], ⟨37, true, (206791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [59, 16, 3, 79, 43, 12, 27], ⟨67, true, (38283/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 17, 4, 80, 48, 49, 27], ⟨78, true, (34253/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [61, 18, 5, 81, 61], ⟨479, false, (5459/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 19, 6, 82, 81, 35, 44], ⟨678, true, (55727/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [61, 78, 20, 21, 56, 25, 84], ⟨457, true, (165431/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [62, 79, 21, 22, 55, 83, 56], ⟨478, true, (101937/1000000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (101937/1000000)⟩, ⟨457, true, (165431/1000000)⟩, ⟨678, true, (55727/500000)⟩, ⟨479, false, (5459/15625)⟩, ⟨78, true, (34253/200000)⟩, ⟨67, true, (38283/250000)⟩, ⟨37, true, (206791/1000000)⟩, ⟨27, true, (467/2500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [63, 80, 22, 23, 28, 39, 51], ⟨578, true, (168499/1000000)⟩⟩, ⟨.polynomial 48, [8, 104, 96], ⟨25, true, (233/625)⟩⟩, ⟨.polynomial 49, [80, 102, 19], ⟨26, false, (73383/200000)⟩⟩, ⟨.polynomial 73, [9, 106, 48], ⟨35, true, (94151/200000)⟩⟩, ⟨.polynomial 74, [52, 104, 24], ⟨38, true, (351481/1000000)⟩⟩, ⟨.polynomial 50, [11, 48, 93], ⟨39, true, (50003/125000)⟩⟩, ⟨.polynomial 51, [50, 109, 7], ⟨45, true, (12273/31250)⟩⟩, ⟨.polynomial 75, [110, 11, 6], ⟨58, true, (108191/250000)⟩⟩]
def state32 : List Endpoint := [⟨58, true, (108191/250000)⟩, ⟨45, true, (12273/31250)⟩, ⟨39, true, (50003/125000)⟩, ⟨38, true, (351481/1000000)⟩, ⟨35, true, (94151/200000)⟩, ⟨26, false, (73383/200000)⟩, ⟨25, true, (233/625)⟩, ⟨578, true, (168499/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [13, 51, 88], ⟨69, true, (69273/200000)⟩⟩, ⟨.polynomial 53, [13, 52, 17], ⟨89, true, (107767/250000)⟩⟩, ⟨.polynomial 54, [108, 106, 37], ⟨245, true, (191313/500000)⟩⟩, ⟨.polynomial 76, [109, 48, 37], ⟨124, true, (59371/125000)⟩⟩, ⟨.polynomial 55, [110, 54, 37], ⟨247, true, (403383/1000000)⟩⟩, ⟨.polynomial 88, [111, 42, 37], ⟨249, true, (695097/1000000)⟩⟩, ⟨.polynomial 77, [51, 31, 52], ⟨128, true, (411409/1000000)⟩⟩, ⟨.polynomial 89, [56, 61, 41], ⟨134, true, (107041/250000)⟩⟩]
def state33 : List Endpoint := [⟨134, true, (107041/250000)⟩, ⟨128, true, (411409/1000000)⟩, ⟨249, true, (695097/1000000)⟩, ⟨247, true, (403383/1000000)⟩, ⟨124, true, (59371/125000)⟩, ⟨245, true, (191313/500000)⟩, ⟨89, true, (107767/250000)⟩, ⟨69, true, (69273/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨134, true, (107041/250000)⟩, ⟨128, true, (411409/1000000)⟩, ⟨249, true, (695097/1000000)⟩, ⟨247, true, (403383/1000000)⟩, ⟨124, true, (59371/125000)⟩, ⟨245, true, (191313/500000)⟩, ⟨89, true, (107767/250000)⟩, ⟨69, true, (69273/200000)⟩, ⟨58, true, (108191/250000)⟩, ⟨45, true, (12273/31250)⟩, ⟨39, true, (50003/125000)⟩, ⟨38, true, (351481/1000000)⟩, ⟨35, true, (94151/200000)⟩, ⟨26, false, (73383/200000)⟩, ⟨25, true, (233/625)⟩, ⟨578, true, (168499/1000000)⟩, ⟨478, true, (101937/1000000)⟩, ⟨457, true, (165431/1000000)⟩, ⟨678, true, (55727/500000)⟩, ⟨479, false, (5459/15625)⟩, ⟨67, true, (38283/250000)⟩, ⟨37, true, (206791/1000000)⟩, ⟨789, true, (15957/100000)⟩, ⟨479, true, (170149/1000000)⟩, ⟨467, false, (134231/500000)⟩, ⟨27, false, (218041/500000)⟩, ⟨17, true, (97567/1000000)⟩, ⟨689, false, (400699/1000000)⟩, ⟨469, false, (44273/100000)⟩, ⟨269, false, (522163/1000000)⟩, ⟨268, true, (115667/1000000)⟩, ⟨569, true, (35371/250000)⟩, ⟨368, true, (32523/250000)⟩, ⟨67, false, (91399/250000)⟩, ⟨179, true, (66603/500000)⟩, ⟨167, true, (111291/1000000)⟩, ⟨469, true, (65333/250000)⟩, ⟨467, true, (77809/500000)⟩, ⟨146, true, (182113/1000000)⟩, ⟨269, true, (68153/200000)⟩, ⟨239, true, (194611/500000)⟩, ⟨178, true, (54917/500000)⟩, ⟨346, true, (112021/1000000)⟩, ⟨689, true, (40387/200000)⟩, ⟨137, true, (82351/500000)⟩, ⟨248, true, (10811/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 56, 57, 63, 66, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [42, 73, 37], ⟨347, true, (360639/1000000)⟩⟩, ⟨.polynomial 58, [43, 73, 37], ⟨349, true, (466353/1000000)⟩⟩, ⟨.polynomial 78, [46, 73, 36], ⟨139, true, (97727/250000)⟩⟩, ⟨.polynomial 59, [76, 35, 21], ⟨378, true, (167273/500000)⟩⟩, ⟨.polynomial 0, [36, 76, 47], ⟨389, true, (425027/1000000)⟩⟩, ⟨.polynomial 60, [22, 73, 71], ⟨145, true, (351431/1000000)⟩⟩, ⟨.polynomial 1, [74, 29, 40], ⟨149, true, (79271/200000)⟩⟩, ⟨.polynomial 79, [42, 41, 70], ⟨169, true, (337497/1000000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (337497/1000000)⟩, ⟨149, true, (79271/200000)⟩, ⟨145, true, (351431/1000000)⟩, ⟨389, true, (425027/1000000)⟩, ⟨378, true, (167273/500000)⟩, ⟨139, true, (97727/250000)⟩, ⟨349, true, (466353/1000000)⟩, ⟨347, true, (360639/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 80, [49, 42, 30], ⟨189, true, (40261/100000)⟩⟩, ⟨.polynomial 61, [90, 11, 49, 54, 62], ⟨234, true, (121761/1000000)⟩⟩, ⟨.polynomial 5, [55, 79, 12, 80, 66], ⟨489, true, (54129/500000)⟩⟩, ⟨.polynomial 90, [49, 0, 4, 78, 39], ⟨148, true, (127789/1000000)⟩⟩, ⟨.polynomial 7, [100, 5, 95, 16, 66], ⟨14, true, (8799/62500)⟩⟩, ⟨.polynomial 81, [101, 4, 96, 14, 67], ⟨18, true, (5261/40000)⟩⟩, ⟨.polynomial 8, [96, 53, 21, 44, 41], ⟨26, true, (2798/15625)⟩⟩, ⟨.polynomial 91, [97, 87, 22, 47, 42], ⟨36, true, (33509/250000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (33509/250000)⟩, ⟨26, true, (2798/15625)⟩, ⟨18, true, (5261/40000)⟩, ⟨14, true, (8799/62500)⟩, ⟨148, true, (127789/1000000)⟩, ⟨489, true, (54129/500000)⟩, ⟨234, true, (121761/1000000)⟩, ⟨189, true, (40261/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [98, 52, 23, 83, 43], ⟨46, true, (141043/1000000)⟩⟩, ⟨.polynomial 93, [97, 9, 56, 55, 45], ⟨126, true, (42213/200000)⟩⟩, ⟨.polynomial 9, [21, 89, 94, 17, 37], ⟨237, true, (101687/500000)⟩⟩, ⟨.polynomial 82, [30, 89, 27, 93, 71], ⟨48, true, (63357/500000)⟩⟩, ⟨.polynomial 10, [101, 9, 95, 94, 70], ⟨248, true, (10813/100000)⟩⟩, ⟨.polynomial 13, [98, 10, 96, 90, 76], ⟨589, true, (1689/15625)⟩⟩, ⟨.polynomial 94, [24, 85, 98, 58, 51], ⟨479, true, (34069/200000)⟩⟩, ⟨.polynomial 14, [27, 108, 91, 37, 26, 109, 82], ⟨127, true, (168633/1000000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (168633/1000000)⟩, ⟨479, true, (34069/200000)⟩, ⟨589, true, (1689/15625)⟩, ⟨248, true, (10813/100000)⟩, ⟨48, true, (63357/500000)⟩, ⟨237, true, (101687/500000)⟩, ⟨126, true, (42213/200000)⟩, ⟨46, true, (141043/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [24, 109, 92, 36, 23, 110, 83], ⟨137, true, (84883/500000)⟩⟩, ⟨.polynomial 19, [107, 27, 31, 105, 32, 4, 87], ⟨689, true, (103033/500000)⟩⟩, ⟨.polynomial 83, [18, 16, 98, 30, 23, 106, 81], ⟨136, true, (138757/1000000)⟩⟩, ⟨.polynomial 84, [32, 98, 96, 8, 104, 26, 82], ⟨357, true, (176973/1000000)⟩⟩, ⟨.polynomial 63, [15, 99, 96, 38, 54, 26, 79], ⟨47, true, (69417/500000)⟩⟩, ⟨.polynomial 64, [114, 22, 93, 16, 113, 97, 78], ⟨79, true, (20363/200000)⟩⟩, ⟨.polynomial 26, [101, 34, 106, 30, 70, 98, 78], ⟨237, true, (52203/250000)⟩⟩, ⟨.polynomial 27, [94, 35, 107, 69, 70, 99, 79], ⟨267, true, (161227/1000000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (161227/1000000)⟩, ⟨237, true, (52203/250000)⟩, ⟨79, true, (20363/200000)⟩, ⟨47, true, (69417/500000)⟩, ⟨357, true, (176973/1000000)⟩, ⟨136, true, (138757/1000000)⟩, ⟨689, true, (103033/500000)⟩, ⟨137, true, (84883/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨267, true, (161227/1000000)⟩, ⟨237, true, (52203/250000)⟩, ⟨79, true, (20363/200000)⟩, ⟨47, true, (69417/500000)⟩, ⟨357, true, (176973/1000000)⟩, ⟨136, true, (138757/1000000)⟩, ⟨689, true, (103033/500000)⟩, ⟨137, true, (84883/500000)⟩, ⟨127, true, (168633/1000000)⟩, ⟨479, true, (34069/200000)⟩, ⟨589, true, (1689/15625)⟩, ⟨248, true, (10813/100000)⟩, ⟨48, true, (63357/500000)⟩, ⟨126, true, (42213/200000)⟩, ⟨46, true, (141043/1000000)⟩, ⟨36, true, (33509/250000)⟩, ⟨26, true, (2798/15625)⟩, ⟨18, true, (5261/40000)⟩, ⟨14, true, (8799/62500)⟩, ⟨148, true, (127789/1000000)⟩, ⟨489, true, (54129/500000)⟩, ⟨145, true, (351431/1000000)⟩, ⟨389, true, (425027/1000000)⟩, ⟨378, true, (167273/500000)⟩, ⟨249, true, (695097/1000000)⟩, ⟨124, true, (59371/125000)⟩, ⟨245, true, (191313/500000)⟩, ⟨58, true, (108191/250000)⟩, ⟨45, true, (12273/31250)⟩, ⟨26, false, (73383/200000)⟩, ⟨25, true, (233/625)⟩, ⟨578, true, (168499/1000000)⟩, ⟨478, true, (101937/1000000)⟩, ⟨457, true, (165431/1000000)⟩, ⟨67, true, (38283/250000)⟩, ⟨37, true, (206791/1000000)⟩, ⟨467, false, (134231/500000)⟩, ⟨27, false, (218041/500000)⟩, ⟨17, true, (97567/1000000)⟩, ⟨268, true, (115667/1000000)⟩, ⟨569, true, (35371/250000)⟩, ⟨67, false, (91399/250000)⟩, ⟨179, true, (66603/500000)⟩, ⟨469, true, (65333/250000)⟩, ⟨467, true, (77809/500000)⟩, ⟨146, true, (182113/1000000)⟩, ⟨239, true, (194611/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 34, 36, 37, 40, 41, 45, 46, 47, 48, 49, 52, 53, 56, 57, 58, 62, 63, 65, 66, 68, 69, 70, 72, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [62, 21, 63, 45, 40, 67, 49], ⟨567, true, (27267/250000)⟩⟩, ⟨.polynomial 66, [81, 44, 23, 80, 47, 67, 53], ⟨346, true, (28531/250000)⟩⟩, ⟨.polynomial 29, [13, 44, 22, 10, 76, 69, 56], ⟨178, true, (55449/500000)⟩⟩, ⟨.polynomial 67, [29, 84, 31, 42, 33, 69, 64], ⟨568, true, (167653/1000000)⟩⟩, ⟨.polynomial 85, [29, 85, 22, 43, 91, 70, 65], ⟨168, true, (12519/125000)⟩⟩, ⟨.polynomial 33, [21, 19, 84], ⟨24, true, (82623/200000)⟩⟩, ⟨.polynomial 36, [21, 20, 4], ⟨34, true, (389203/1000000)⟩⟩, ⟨.polynomial 68, [42, 9, 77], ⟨39, true, (200803/500000)⟩⟩]
def state38 : List Endpoint := [⟨39, true, (200803/500000)⟩, ⟨34, true, (389203/1000000)⟩, ⟨24, true, (82623/200000)⟩, ⟨168, true, (12519/125000)⟩, ⟨568, true, (167653/1000000)⟩, ⟨178, true, (55449/500000)⟩, ⟨346, true, (28531/250000)⟩, ⟨567, true, (27267/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [11, 92, 41], ⟨45, true, (79453/200000)⟩⟩, ⟨.polynomial 37, [12, 11, 18], ⟨49, true, (205497/500000)⟩⟩, ⟨.polynomial 70, [44, 12, 72], ⟨69, true, (347947/1000000)⟩⟩, ⟨.polynomial 38, [12, 86, 81], ⟨239, true, (98703/250000)⟩⟩, ⟨.polynomial 71, [91, 25, 57], ⟨124, true, (243089/500000)⟩⟩, ⟨.polynomial 40, [92, 13, 57], ⟨247, true, (81969/200000)⟩⟩, ⟨.polynomial 43, [14, 89, 76], ⟨269, true, (347227/1000000)⟩⟩, ⟨.polynomial 95, [13, 20, 60], ⟨134, true, (217497/500000)⟩⟩]
def state39 : List Endpoint := [⟨134, true, (217497/500000)⟩, ⟨269, true, (347227/1000000)⟩, ⟨247, true, (81969/200000)⟩, ⟨124, true, (243089/500000)⟩, ⟨239, true, (98703/250000)⟩, ⟨69, true, (347947/1000000)⟩, ⟨49, true, (205497/500000)⟩, ⟨45, true, (79453/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 96, [20, 23, 81], ⟨135, true, (439739/1000000)⟩⟩, ⟨.polynomial 97, [84, 26, 59], ⟨149, true, (396551/1000000)⟩⟩, ⟨.polynomial 72, [83, 49, 15], ⟨158, true, (372397/1000000)⟩⟩, ⟨.polynomial 87, [55, 60], ⟨47, false, (2611/6250)⟩⟩, ⟨.polynomial 98, [41], ⟨134, false, (648569/1000000)⟩⟩, ⟨.polynomial 98, [5], ⟨145, false, (282503/500000)⟩⟩, ⟨.polynomial 99, [5], ⟨345, false, (560261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 62, 104, 39, 14, 49, 92], ⟨456, true, (10047/50000)⟩⟩]
def state40 : List Endpoint := [⟨456, true, (10047/50000)⟩, ⟨345, false, (560261/1000000)⟩, ⟨145, false, (282503/500000)⟩, ⟨134, false, (648569/1000000)⟩, ⟨47, false, (2611/6250)⟩, ⟨158, true, (372397/1000000)⟩, ⟨149, true, (396551/1000000)⟩, ⟨135, true, (439739/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 63, 105, 40, 42, 11, 43], ⟨146, true, (188307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 64, 106, 41, 28, 11, 57], ⟨467, true, (79551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [86, 65, 107, 42, 16, 50, 46], ⟨469, true, (263913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 66, 108, 43, 65, 35, 24], ⟨167, true, (113197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [86, 61, 112, 31, 110, 10, 92], ⟨179, true, (133913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, false⟩, [84, 5, 107, 108, 66, 9, 113], ⟨67, false, (181151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [78, 4, 30, 109, 110, 103, 53], ⟨368, true, (130627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [79, 5, 31, 110, 107, 99, 94], ⟨569, true, (142569/1000000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (142569/1000000)⟩, ⟨368, true, (130627/1000000)⟩, ⟨67, false, (181151/500000)⟩, ⟨179, true, (133913/1000000)⟩, ⟨167, true, (113197/1000000)⟩, ⟨469, true, (263913/1000000)⟩, ⟨467, true, (79551/500000)⟩, ⟨146, true, (188307/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, false⟩, [86, 5, 17, 111, 93, 22], ⟨46, false, (299833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [87, 6, 18, 112, 120, 51, 115], ⟨16, true, (111929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [88, 7, 19, 113, 45, 108], ⟨268, true, (14559/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [89, 8, 20, 114, 89], ⟨269, false, (259791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [90, 9, 21, 115, 90], ⟨469, false, (109067/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [91, 10, 22, 116, 89, 57], ⟨689, false, (393381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [92, 47, 113, 24, 125, 56, 120], ⟨17, true, (9807/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 101, 114, 39, 68, 98], ⟨27, false, (43521/100000)⟩⟩]
def state42 : List Endpoint := [⟨27, false, (43521/100000)⟩, ⟨17, true, (9807/100000)⟩, ⟨689, false, (393381/1000000)⟩, ⟨469, false, (109067/250000)⟩, ⟨269, false, (259791/500000)⟩, ⟨268, true, (14559/125000)⟩, ⟨16, true, (111929/1000000)⟩, ⟨46, false, (299833/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨27, false, (43521/100000)⟩, ⟨17, true, (9807/100000)⟩, ⟨689, false, (393381/1000000)⟩, ⟨469, false, (109067/250000)⟩, ⟨269, false, (259791/500000)⟩, ⟨268, true, (14559/125000)⟩, ⟨16, true, (111929/1000000)⟩, ⟨46, false, (299833/1000000)⟩, ⟨569, true, (142569/1000000)⟩, ⟨368, true, (130627/1000000)⟩, ⟨67, false, (181151/500000)⟩, ⟨179, true, (133913/1000000)⟩, ⟨167, true, (113197/1000000)⟩, ⟨469, true, (263913/1000000)⟩, ⟨467, true, (79551/500000)⟩, ⟨146, true, (188307/1000000)⟩, ⟨456, true, (10047/50000)⟩, ⟨345, false, (560261/1000000)⟩, ⟨145, false, (282503/500000)⟩, ⟨134, false, (648569/1000000)⟩, ⟨158, true, (372397/1000000)⟩, ⟨269, true, (347227/1000000)⟩, ⟨239, true, (98703/250000)⟩, ⟨69, true, (347947/1000000)⟩, ⟨39, true, (200803/500000)⟩, ⟨34, true, (389203/1000000)⟩, ⟨24, true, (82623/200000)⟩, ⟨168, true, (12519/125000)⟩, ⟨568, true, (167653/1000000)⟩, ⟨178, true, (55449/500000)⟩, ⟨346, true, (28531/250000)⟩, ⟨567, true, (27267/250000)⟩, ⟨267, true, (161227/1000000)⟩, ⟨237, true, (52203/250000)⟩, ⟨79, true, (20363/200000)⟩, ⟨47, true, (69417/500000)⟩, ⟨357, true, (176973/1000000)⟩, ⟨136, true, (138757/1000000)⟩, ⟨689, true, (103033/500000)⟩, ⟨137, true, (84883/500000)⟩, ⟨589, true, (1689/15625)⟩, ⟨248, true, (10813/100000)⟩, ⟨48, true, (63357/500000)⟩, ⟨126, true, (42213/200000)⟩, ⟨46, true, (141043/1000000)⟩, ⟨18, true, (5261/40000)⟩, ⟨148, true, (127789/1000000)⟩, ⟨489, true, (54129/500000)⟩, ⟨145, true, (351431/1000000)⟩, ⟨249, true, (695097/1000000)⟩, ⟨58, true, (108191/250000)⟩, ⟨25, true, (233/625)⟩, ⟨457, true, (165431/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 57, 59, 60, 61, 64, 67, 70, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [4, 68, 81, 32, 85, 3], ⟨467, false, (263447/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [5, 69, 82, 33, 50, 14], ⟨479, true, (171653/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 70, 83, 34, 82, 40], ⟨789, true, (80551/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 74, 76, 55, 29, 54, 96], ⟨27, true, (95873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 75, 77, 56, 46, 54, 49], ⟨78, true, (89249/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 76, 78, 57, 22, 24], ⟨347, false, (6591/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [61, 17, 4, 79, 31, 98, 30], ⟨37, true, (3309/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 18, 5, 80, 51, 13, 30], ⟨67, true, (156837/1000000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (156837/1000000)⟩, ⟨37, true, (3309/15625)⟩, ⟨347, false, (6591/12500)⟩, ⟨78, true, (89249/500000)⟩, ⟨27, true, (95873/500000)⟩, ⟨789, true, (80551/500000)⟩, ⟨479, true, (171653/1000000)⟩, ⟨467, false, (263447/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 19, 6, 81, 80, 35, 46], ⟨678, true, (113401/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [62, 77, 20, 21, 57, 25, 83], ⟨457, true, (83903/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [63, 78, 21, 22, 56, 82, 57], ⟨478, true, (20529/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [64, 79, 22, 23, 31, 39, 51], ⟨578, true, (17137/100000)⟩⟩, ⟨.polynomial 48, [8, 102, 95], ⟨25, true, (188873/500000)⟩⟩, ⟨.polynomial 73, [6, 103, 49], ⟨35, true, (481749/1000000)⟩⟩, ⟨.polynomial 50, [7, 48, 90], ⟨39, true, (406591/1000000)⟩⟩, ⟨.polynomial 51, [50, 105, 5], ⟨45, true, (9991/25000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (9991/25000)⟩, ⟨39, true, (406591/1000000)⟩, ⟨35, true, (481749/1000000)⟩, ⟨25, true, (188873/500000)⟩, ⟨578, true, (17137/100000)⟩, ⟨478, true, (20529/200000)⟩, ⟨457, true, (83903/500000)⟩, ⟨678, true, (113401/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 100, [106, 8, 47], ⟨56, true, (71781/200000)⟩⟩, ⟨.polynomial 75, [107, 12, 5], ⟨58, true, (110717/250000)⟩⟩, ⟨.polynomial 52, [10, 52, 86], ⟨69, true, (87913/250000)⟩⟩, ⟨.polynomial 53, [14, 53, 16], ⟨89, true, (88283/200000)⟩⟩, ⟨.polynomial 54, [105, 104, 36], ⟨245, true, (19347/50000)⟩⟩, ⟨.polynomial 76, [106, 64, 36], ⟨124, true, (123093/250000)⟩⟩, ⟨.polynomial 55, [107, 54, 36], ⟨247, true, (413329/1000000)⟩⟩, ⟨.polynomial 88, [108, 44, 36], ⟨249, true, (35207/50000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (35207/50000)⟩, ⟨247, true, (413329/1000000)⟩, ⟨124, true, (123093/250000)⟩, ⟨245, true, (19347/50000)⟩, ⟨89, true, (88283/200000)⟩, ⟨69, true, (87913/250000)⟩, ⟨58, true, (110717/250000)⟩, ⟨56, true, (71781/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [67, 29, 51], ⟨128, true, (427689/1000000)⟩⟩, ⟨.polynomial 89, [55, 62, 40], ⟨134, true, (110297/250000)⟩⟩, ⟨.polynomial 57, [56, 104, 40], ⟨347, true, (183113/500000)⟩⟩, ⟨.polynomial 58, [57, 104, 40], ⟨349, true, (471037/1000000)⟩⟩, ⟨.polynomial 78, [67, 104, 39], ⟨139, true, (396679/1000000)⟩⟩, ⟨.polynomial 59, [107, 38, 20], ⟨378, true, (84257/250000)⟩⟩, ⟨.polynomial 0, [39, 107, 68], ⟨389, true, (429693/1000000)⟩⟩, ⟨.polynomial 60, [21, 104, 102], ⟨145, true, (176903/500000)⟩⟩]
def state46 : List Endpoint := [⟨145, true, (176903/500000)⟩, ⟨389, true, (429693/1000000)⟩, ⟨378, true, (84257/250000)⟩, ⟨139, true, (396679/1000000)⟩, ⟨349, true, (471037/1000000)⟩, ⟨347, true, (183113/500000)⟩, ⟨134, true, (110297/250000)⟩, ⟨128, true, (427689/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 1, [105, 30, 43], ⟨149, true, (199283/500000)⟩⟩, ⟨.polynomial 79, [45, 44, 101], ⟨169, true, (34011/100000)⟩⟩, ⟨.polynomial 80, [63, 45, 31], ⟨189, true, (405913/1000000)⟩⟩, ⟨.polynomial 61, [121, 11, 57, 76, 93], ⟨234, true, (123419/1000000)⟩⟩, ⟨.polynomial 101, [61, 111, 20, 115, 53], ⟨48, true, (130943/1000000)⟩⟩, ⟨.polynomial 5, [78, 111, 13, 112, 98], ⟨489, true, (109479/1000000)⟩⟩, ⟨.polynomial 90, [53, 0, 5, 110, 41], ⟨148, true, (132217/1000000)⟩⟩, ⟨.polynomial 7, [132, 6, 127, 17, 98], ⟨14, true, (143953/1000000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (143953/1000000)⟩, ⟨148, true, (132217/1000000)⟩, ⟨489, true, (109479/1000000)⟩, ⟨48, true, (130943/1000000)⟩, ⟨234, true, (123419/1000000)⟩, ⟨189, true, (405913/1000000)⟩, ⟨169, true, (34011/100000)⟩, ⟨149, true, (199283/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨14, true, (143953/1000000)⟩, ⟨148, true, (132217/1000000)⟩, ⟨489, true, (109479/1000000)⟩, ⟨48, true, (130943/1000000)⟩, ⟨234, true, (123419/1000000)⟩, ⟨189, true, (405913/1000000)⟩, ⟨169, true, (34011/100000)⟩, ⟨149, true, (199283/500000)⟩, ⟨145, true, (176903/500000)⟩, ⟨389, true, (429693/1000000)⟩, ⟨378, true, (84257/250000)⟩, ⟨139, true, (396679/1000000)⟩, ⟨349, true, (471037/1000000)⟩, ⟨347, true, (183113/500000)⟩, ⟨134, true, (110297/250000)⟩, ⟨128, true, (427689/1000000)⟩, ⟨249, true, (35207/50000)⟩, ⟨247, true, (413329/1000000)⟩, ⟨124, true, (123093/250000)⟩, ⟨245, true, (19347/50000)⟩, ⟨89, true, (88283/200000)⟩, ⟨69, true, (87913/250000)⟩, ⟨58, true, (110717/250000)⟩, ⟨56, true, (71781/200000)⟩, ⟨39, true, (406591/1000000)⟩, ⟨35, true, (481749/1000000)⟩, ⟨25, true, (188873/500000)⟩, ⟨578, true, (17137/100000)⟩, ⟨478, true, (20529/200000)⟩, ⟨457, true, (83903/500000)⟩, ⟨67, true, (156837/1000000)⟩, ⟨37, true, (3309/15625)⟩, ⟨347, false, (6591/12500)⟩, ⟨467, false, (263447/1000000)⟩, ⟨27, false, (43521/100000)⟩, ⟨17, true, (9807/100000)⟩, ⟨689, false, (393381/1000000)⟩, ⟨469, false, (109067/250000)⟩, ⟨269, false, (259791/500000)⟩, ⟨46, false, (299833/1000000)⟩, ⟨569, true, (142569/1000000)⟩, ⟨368, true, (130627/1000000)⟩, ⟨67, false, (181151/500000)⟩, ⟨179, true, (133913/1000000)⟩, ⟨469, true, (263913/1000000)⟩, ⟨467, true, (79551/500000)⟩, ⟨146, true, (188307/1000000)⟩, ⟨456, true, (10047/50000)⟩, ⟨145, false, (282503/500000)⟩, ⟨134, false, (648569/1000000)⟩, ⟨269, true, (347227/1000000)⟩, ⟨239, true, (98703/250000)⟩, ⟨237, true, (52203/250000)⟩, ⟨689, true, (103033/500000)⟩, ⟨46, true, (141043/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 53, 54, 55, 56, 58, 59, 61, 62, 73, 78, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 81, [95, 5, 90, 15, 61], ⟨18, true, (134689/1000000)⟩⟩, ⟨.polynomial 102, [55, 51, 22, 88, 38], ⟨26, true, (93609/500000)⟩⟩, ⟨.polynomial 91, [91, 81, 23, 43, 38], ⟨36, true, (34689/250000)⟩⟩, ⟨.polynomial 103, [26, 77, 92, 50, 42], ⟨568, true, (10853/62500)⟩⟩, ⟨.polynomial 92, [93, 48, 25, 78, 40], ⟨46, true, (72763/500000)⟩⟩, ⟨.polynomial 93, [92, 11, 55, 51, 42], ⟨126, true, (1779/8000)⟩⟩, ⟨.polynomial 104, [93, 59, 56, 80, 43], ⟨268, true, (58973/500000)⟩⟩, ⟨.polynomial 10, [95, 9, 89, 88, 65], ⟨248, true, (54147/500000)⟩⟩]
def state48 : List Endpoint := [⟨248, true, (54147/500000)⟩, ⟨268, true, (58973/500000)⟩, ⟨126, true, (1779/8000)⟩, ⟨46, true, (72763/500000)⟩, ⟨568, true, (10853/62500)⟩, ⟨36, true, (34689/250000)⟩, ⟨26, true, (93609/500000)⟩, ⟨18, true, (134689/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [92, 10, 90, 84, 70], ⟨589, true, (21697/200000)⟩⟩, ⟨.polynomial 94, [25, 79, 92, 53, 47], ⟨479, true, (173271/1000000)⟩⟩, ⟨.polynomial 14, [28, 102, 85, 36, 27, 103, 76], ⟨127, true, (86493/500000)⟩⟩, ⟨.polynomial 15, [25, 103, 86, 36, 24, 104, 77], ⟨137, true, (43439/250000)⟩⟩, ⟨.polynomial 17, [99, 32, 62, 15, 28, 101, 80], ⟨469, true, (132043/500000)⟩⟩, ⟨.polynomial 83, [19, 17, 92, 31, 24, 100, 75], ⟨136, true, (142223/1000000)⟩⟩, ⟨.polynomial 84, [33, 92, 90, 66, 98, 27, 76], ⟨357, true, (89893/500000)⟩⟩, ⟨.polynomial 63, [15, 93, 90, 39, 50, 27, 74], ⟨47, true, (4411/31250)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (4411/31250)⟩, ⟨357, true, (89893/500000)⟩, ⟨136, true, (142223/1000000)⟩, ⟨469, true, (132043/500000)⟩, ⟨137, true, (43439/250000)⟩, ⟨127, true, (86493/500000)⟩, ⟨479, true, (173271/1000000)⟩, ⟨589, true, (21697/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [108, 23, 87, 16, 107, 91, 64], ⟨79, true, (52303/500000)⟩⟩, ⟨.polynomial 26, [95, 35, 100, 31, 68, 92, 74], ⟨237, true, (26829/125000)⟩⟩, ⟨.polynomial 27, [88, 36, 101, 64, 68, 93, 75], ⟨267, true, (41521/250000)⟩⟩, ⟨.polynomial 65, [89, 27, 90, 65, 59, 94, 76], ⟨567, true, (110627/1000000)⟩⟩, ⟨.polynomial 66, [108, 7, 29, 107, 71, 94, 80], ⟨346, true, (7219/62500)⟩⟩, ⟨.polynomial 29, [13, 64, 23, 10, 103, 96, 83], ⟨178, true, (27947/250000)⟩⟩, ⟨.polynomial 85, [40, 111, 22, 15, 117, 96, 91], ⟨168, true, (6469/62500)⟩⟩, ⟨.polynomial 105, [30, 64, 34, 97, 35, 0, 72], ⟨689, true, (212327/1000000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (212327/1000000)⟩, ⟨168, true, (6469/62500)⟩, ⟨178, true, (27947/250000)⟩, ⟨346, true, (7219/62500)⟩, ⟨567, true, (110627/1000000)⟩, ⟨267, true, (41521/250000)⟩, ⟨237, true, (26829/125000)⟩, ⟨79, true, (52303/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [22, 19, 111], ⟨24, true, (26609/62500)⟩⟩, ⟨.polynomial 35, [93, 114, 18], ⟨26, false, (91159/250000)⟩⟩, ⟨.polynomial 36, [23, 21, 5], ⟨34, true, (199893/500000)⟩⟩, ⟨.polynomial 68, [58, 10, 105], ⟨39, true, (204691/500000)⟩⟩, ⟨.polynomial 69, [12, 120, 57], ⟨45, true, (200979/500000)⟩⟩, ⟨.polynomial 37, [13, 12, 19], ⟨49, true, (419029/1000000)⟩⟩, ⟨.polynomial 106, [122, 60, 10], ⟨56, true, (22529/62500)⟩⟩, ⟨.polynomial 38, [13, 114, 109], ⟨239, true, (50079/125000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (50079/125000)⟩, ⟨56, true, (22529/62500)⟩, ⟨49, true, (419029/1000000)⟩, ⟨45, true, (200979/500000)⟩, ⟨39, true, (204691/500000)⟩, ⟨34, true, (199893/500000)⟩, ⟨26, false, (91159/250000)⟩, ⟨24, true, (26609/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨239, true, (50079/125000)⟩, ⟨56, true, (22529/62500)⟩, ⟨49, true, (419029/1000000)⟩, ⟨45, true, (200979/500000)⟩, ⟨39, true, (204691/500000)⟩, ⟨34, true, (199893/500000)⟩, ⟨26, false, (91159/250000)⟩, ⟨24, true, (26609/62500)⟩, ⟨689, true, (212327/1000000)⟩, ⟨168, true, (6469/62500)⟩, ⟨178, true, (27947/250000)⟩, ⟨346, true, (7219/62500)⟩, ⟨567, true, (110627/1000000)⟩, ⟨267, true, (41521/250000)⟩, ⟨237, true, (26829/125000)⟩, ⟨79, true, (52303/500000)⟩, ⟨47, true, (4411/31250)⟩, ⟨357, true, (89893/500000)⟩, ⟨136, true, (142223/1000000)⟩, ⟨469, true, (132043/500000)⟩, ⟨137, true, (43439/250000)⟩, ⟨127, true, (86493/500000)⟩, ⟨479, true, (173271/1000000)⟩, ⟨589, true, (21697/200000)⟩, ⟨248, true, (54147/500000)⟩, ⟨268, true, (58973/500000)⟩, ⟨126, true, (1779/8000)⟩, ⟨46, true, (72763/500000)⟩, ⟨568, true, (10853/62500)⟩, ⟨26, true, (93609/500000)⟩, ⟨18, true, (134689/1000000)⟩, ⟨14, true, (143953/1000000)⟩, ⟨148, true, (132217/1000000)⟩, ⟨489, true, (109479/1000000)⟩, ⟨48, true, (130943/1000000)⟩, ⟨169, true, (34011/100000)⟩, ⟨145, true, (176903/500000)⟩, ⟨378, true, (84257/250000)⟩, ⟨245, true, (19347/50000)⟩, ⟨58, true, (110717/250000)⟩, ⟨25, true, (188873/500000)⟩, ⟨578, true, (17137/100000)⟩, ⟨478, true, (20529/200000)⟩, ⟨457, true, (83903/500000)⟩, ⟨347, false, (6591/12500)⟩, ⟨467, false, (263447/1000000)⟩, ⟨27, false, (43521/100000)⟩, ⟨17, true, (9807/100000)⟩, ⟨67, false, (181151/500000)⟩, ⟨179, true, (133913/1000000)⟩, ⟨467, true, (79551/500000)⟩, ⟨146, true, (188307/1000000)⟩, ⟨269, true, (347227/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38, 40, 42, 51, 54, 58, 59, 60, 61, 64, 65, 66, 67, 74, 75, 77, 78, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 71, [85, 26, 51], ⟨124, true, (251841/500000)⟩⟩, ⟨.polynomial 40, [86, 14, 51], ⟨247, true, (209093/500000)⟩⟩, ⟨.polynomial 107, [87, 62, 21], ⟨269, false, (519409/1000000)⟩⟩, ⟨.polynomial 107, [88, 55, 22], ⟨249, true, (704313/1000000)⟩⟩, ⟨.polynomial 108, [30, 29, 13], ⟨128, true, (17753/40000)⟩⟩, ⟨.polynomial 43, [18, 86, 73], ⟨269, true, (88021/250000)⟩⟩, ⟨.polynomial 95, [17, 24, 57], ⟨134, true, (223017/500000)⟩⟩, ⟨.polynomial 96, [24, 27, 78], ⟨135, true, (223271/500000)⟩⟩]
def state52 : List Endpoint := [⟨135, true, (223271/500000)⟩, ⟨134, true, (223017/500000)⟩, ⟨269, true, (88021/250000)⟩, ⟨128, true, (17753/40000)⟩, ⟨249, true, (704313/1000000)⟩, ⟨269, false, (519409/1000000)⟩, ⟨247, true, (209093/500000)⟩, ⟨124, true, (251841/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 97, [81, 30, 57], ⟨149, true, (50023/125000)⟩⟩, ⟨.polynomial 72, [80, 50, 19], ⟨158, true, (188079/500000)⟩⟩, ⟨.polynomial 109, [45, 7], ⟨129, true, (6697/40000)⟩⟩, ⟨.polynomial 87, [56, 59], ⟨47, false, (50989/125000)⟩⟩, ⟨.polynomial 98, [48], ⟨134, false, (323097/500000)⟩⟩, ⟨.polynomial 98, [6], ⟨145, false, (276983/500000)⟩⟩, ⟨.polynomial 99, [6], ⟨345, false, (276729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 40, 102, 44, 18, 53, 90], ⟨456, true, (50951/250000)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (50951/250000)⟩, ⟨345, false, (276729/500000)⟩, ⟨145, false, (276983/500000)⟩, ⟨134, false, (323097/500000)⟩, ⟨47, false, (50989/125000)⟩, ⟨129, true, (6697/40000)⟩, ⟨158, true, (188079/500000)⟩, ⟨149, true, (50023/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 41, 103, 45, 47, 15, 48], ⟨146, true, (194641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 42, 104, 46, 33, 15, 59], ⟨467, true, (161519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 43, 105, 47, 20, 14, 51], ⟨469, true, (269021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 44, 106, 48, 66, 40, 29], ⟨167, true, (28659/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 63, 110, 36, 108, 11, 90], ⟨179, true, (134403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [75, 3, 34, 106, 67, 9], ⟨67, false, (17991/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [76, 4, 35, 107, 108, 101, 59], ⟨368, true, (65507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [77, 5, 36, 108, 105, 97, 92], ⟨569, true, (71661/500000)⟩⟩]
def state54 : List Endpoint := [⟨569, true, (71661/500000)⟩, ⟨368, true, (65507/500000)⟩, ⟨67, false, (17991/50000)⟩, ⟨179, true, (134403/1000000)⟩, ⟨167, true, (28659/250000)⟩, ⟨469, true, (269021/1000000)⟩, ⟨467, true, (161519/1000000)⟩, ⟨146, true, (194641/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, false⟩, [84, 5, 18, 109, 91, 26], ⟨46, false, (295157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [85, 6, 19, 110, 118, 56, 113], ⟨16, true, (113467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [86, 7, 20, 111, 86], ⟨269, false, (257237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [87, 8, 21, 112, 87], ⟨469, false, (431411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [88, 9, 22, 113, 86, 61], ⟨689, false, (387433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [89, 51, 110, 27, 122, 60, 117], ⟨17, true, (49203/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 98, 111, 43, 36, 95], ⟨27, false, (108351/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [4, 99, 112, 44, 116, 3], ⟨467, false, (25863/100000)⟩⟩]
def state55 : List Endpoint := [⟨467, false, (25863/100000)⟩, ⟨27, false, (108351/250000)⟩, ⟨17, true, (49203/500000)⟩, ⟨689, false, (387433/1000000)⟩, ⟨469, false, (431411/1000000)⟩, ⟨269, false, (257237/500000)⟩, ⟨16, true, (113467/1000000)⟩, ⟨46, false, (295157/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [5, 100, 113, 45, 28, 13], ⟨479, true, (87973/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 101, 114, 46, 113, 41], ⟨789, true, (81917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [78, 16, 112, 45, 21, 107], ⟨146, false, (46287/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 106, 108, 78, 42, 75, 128], ⟨27, true, (24583/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 107, 109, 79, 63, 37, 10], ⟨67, true, (32063/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [23, 108, 110, 80, 71, 76, 67], ⟨78, true, (184443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 109, 111, 81, 23, 25], ⟨347, false, (522143/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [94, 18, 6, 112, 44, 131, 43], ⟨37, true, (53939/250000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (53939/250000)⟩, ⟨347, false, (522143/1000000)⟩, ⟨78, true, (184443/1000000)⟩, ⟨67, true, (32063/200000)⟩, ⟨27, true, (24583/125000)⟩, ⟨146, false, (46287/125000)⟩, ⟨789, true, (81917/500000)⟩, ⟨479, true, (87973/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨37, true, (53939/250000)⟩, ⟨347, false, (522143/1000000)⟩, ⟨78, true, (184443/1000000)⟩, ⟨67, true, (32063/200000)⟩, ⟨27, true, (24583/125000)⟩, ⟨146, false, (46287/125000)⟩, ⟨789, true, (81917/500000)⟩, ⟨479, true, (87973/500000)⟩, ⟨467, false, (25863/100000)⟩, ⟨27, false, (108351/250000)⟩, ⟨17, true, (49203/500000)⟩, ⟨689, false, (387433/1000000)⟩, ⟨469, false, (431411/1000000)⟩, ⟨269, false, (257237/500000)⟩, ⟨46, false, (295157/1000000)⟩, ⟨569, true, (71661/500000)⟩, ⟨368, true, (65507/500000)⟩, ⟨67, false, (17991/50000)⟩, ⟨179, true, (134403/1000000)⟩, ⟨167, true, (28659/250000)⟩, ⟨469, true, (269021/1000000)⟩, ⟨467, true, (161519/1000000)⟩, ⟨146, true, (194641/1000000)⟩, ⟨456, true, (50951/250000)⟩, ⟨145, false, (276983/500000)⟩, ⟨134, false, (323097/500000)⟩, ⟨47, false, (50989/125000)⟩, ⟨129, true, (6697/40000)⟩, ⟨158, true, (188079/500000)⟩, ⟨269, true, (88021/250000)⟩, ⟨128, true, (17753/40000)⟩, ⟨239, true, (50079/125000)⟩, ⟨689, true, (212327/1000000)⟩, ⟨168, true, (6469/62500)⟩, ⟨178, true, (27947/250000)⟩, ⟨346, true, (7219/62500)⟩, ⟨567, true, (110627/1000000)⟩, ⟨267, true, (41521/250000)⟩, ⟨237, true, (26829/125000)⟩, ⟨79, true, (52303/500000)⟩, ⟨357, true, (89893/500000)⟩, ⟨136, true, (142223/1000000)⟩, ⟨137, true, (43439/250000)⟩, ⟨589, true, (21697/200000)⟩, ⟨248, true, (54147/500000)⟩, ⟨126, true, (1779/8000)⟩, ⟨46, true, (72763/500000)⟩, ⟨568, true, (10853/62500)⟩, ⟨148, true, (132217/1000000)⟩, ⟨489, true, (109479/1000000)⟩, ⟨145, true, (176903/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 34, 35, 40, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 63, 64, 66, 67, 68, 72, 73, 76, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 18, 7, 71, 70, 33, 32], ⟨678, true, (115491/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [52, 67, 19, 20, 51, 24, 73], ⟨457, true, (84543/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [53, 68, 20, 21, 50, 72, 51], ⟨478, true, (1297/12500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [54, 69, 21, 22, 31, 50, 46], ⟨578, true, (17389/100000)⟩⟩, ⟨.polynomial 48, [8, 92, 85], ⟨25, true, (47833/125000)⟩⟩, ⟨.polynomial 73, [5, 93, 45], ⟨35, true, (244271/500000)⟩⟩, ⟨.polynomial 50, [6, 45, 80], ⟨39, true, (206681/500000)⟩⟩, ⟨.polynomial 100, [95, 10, 43], ⟨56, true, (181971/500000)⟩⟩]
def state57 : List Endpoint := [⟨56, true, (181971/500000)⟩, ⟨39, true, (206681/500000)⟩, ⟨35, true, (244271/500000)⟩, ⟨25, true, (47833/125000)⟩, ⟨578, true, (17389/100000)⟩, ⟨478, true, (1297/12500)⟩, ⟨457, true, (84543/500000)⟩, ⟨678, true, (115491/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 75, [96, 10, 4], ⟨58, true, (451333/1000000)⟩⟩, ⟨.polynomial 52, [12, 48, 75], ⟨69, true, (357921/1000000)⟩⟩, ⟨.polynomial 53, [12, 49, 16], ⟨89, true, (452883/1000000)⟩⟩, ⟨.polynomial 54, [94, 93, 34], ⟨245, true, (97451/250000)⟩⟩, ⟨.polynomial 76, [95, 57, 34], ⟨124, true, (7969/15625)⟩⟩, ⟨.polynomial 55, [96, 50, 34], ⟨247, true, (420603/1000000)⟩⟩, ⟨.polynomial 88, [97, 43, 34], ⟨249, true, (142821/200000)⟩⟩, ⟨.polynomial 89, [50, 56, 37], ⟨134, true, (28273/62500)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (28273/62500)⟩, ⟨249, true, (142821/200000)⟩, ⟨247, true, (420603/1000000)⟩, ⟨124, true, (7969/15625)⟩, ⟨245, true, (97451/250000)⟩, ⟨89, true, (452883/1000000)⟩, ⟨69, true, (357921/1000000)⟩, ⟨58, true, (451333/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [51, 92, 37], ⟨347, true, (370023/1000000)⟩⟩, ⟨.polynomial 58, [52, 92, 37], ⟨349, true, (19101/40000)⟩⟩, ⟨.polynomial 78, [60, 92, 36], ⟨139, true, (401159/1000000)⟩⟩, ⟨.polynomial 59, [95, 35, 18], ⟨378, true, (67901/200000)⟩⟩, ⟨.polynomial 0, [36, 95, 52], ⟨389, true, (436341/1000000)⟩⟩, ⟨.polynomial 60, [19, 92, 90], ⟨145, true, (177543/500000)⟩⟩, ⟨.polynomial 1, [93, 29, 40], ⟨149, true, (403349/1000000)⟩⟩, ⟨.polynomial 79, [42, 41, 89], ⟨169, true, (342039/1000000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (342039/1000000)⟩, ⟨149, true, (403349/1000000)⟩, ⟨145, true, (177543/500000)⟩, ⟨389, true, (436341/1000000)⟩, ⟨378, true, (67901/200000)⟩, ⟨139, true, (401159/1000000)⟩, ⟨349, true, (19101/40000)⟩, ⟨347, true, (370023/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 80, [58, 42, 30], ⟨189, true, (16401/40000)⟩⟩, ⟨.polynomial 61, [109, 10, 56, 69, 81], ⟨234, true, (125269/1000000)⟩⟩, ⟨.polynomial 5, [70, 98, 11, 99, 85], ⟨489, true, (22169/200000)⟩⟩, ⟨.polynomial 90, [49, 0, 4, 97, 39], ⟨148, true, (428/3125)⟩⟩, ⟨.polynomial 7, [119, 5, 114, 15, 85], ⟨14, true, (147577/1000000)⟩⟩, ⟨.polynomial 81, [120, 4, 115, 59, 86], ⟨18, true, (137961/1000000)⟩⟩, ⟨.polynomial 102, [76, 59, 20, 113, 42], ⟨26, true, (48981/250000)⟩⟩, ⟨.polynomial 91, [116, 106, 21, 47, 42], ⟨36, true, (71679/500000)⟩⟩]
def state60 : List Endpoint := [⟨36, true, (71679/500000)⟩, ⟨26, true, (48981/250000)⟩, ⟨18, true, (137961/1000000)⟩, ⟨14, true, (147577/1000000)⟩, ⟨148, true, (428/3125)⟩, ⟨489, true, (22169/200000)⟩, ⟨234, true, (125269/1000000)⟩, ⟨189, true, (16401/40000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 103, [24, 102, 117, 55, 46], ⟨568, true, (178889/1000000)⟩⟩, ⟨.polynomial 92, [118, 53, 23, 103, 44], ⟨46, true, (37623/250000)⟩⟩, ⟨.polynomial 93, [117, 10, 63, 56, 46], ⟨126, true, (29073/125000)⟩⟩, ⟨.polynomial 104, [118, 67, 64, 105, 47], ⟨268, true, (121671/1000000)⟩⟩, ⟨.polynomial 110, [121, 9, 25, 106, 47], ⟨48, true, (67659/500000)⟩⟩, ⟨.polynomial 10, [121, 10, 115, 114, 91], ⟨248, true, (108479/1000000)⟩⟩, ⟨.polynomial 13, [118, 11, 116, 110, 96], ⟨589, true, (2723/25000)⟩⟩, ⟨.polynomial 94, [24, 105, 118, 59, 52], ⟨479, true, (44429/250000)⟩⟩]
def state61 : List Endpoint := [⟨479, true, (44429/250000)⟩, ⟨589, true, (2723/25000)⟩, ⟨248, true, (108479/1000000)⟩, ⟨48, true, (67659/500000)⟩, ⟨268, true, (121671/1000000)⟩, ⟨126, true, (29073/125000)⟩, ⟨46, true, (37623/250000)⟩, ⟨568, true, (178889/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨479, true, (44429/250000)⟩, ⟨589, true, (2723/25000)⟩, ⟨248, true, (108479/1000000)⟩, ⟨48, true, (67659/500000)⟩, ⟨268, true, (121671/1000000)⟩, ⟨126, true, (29073/125000)⟩, ⟨46, true, (37623/250000)⟩, ⟨568, true, (178889/1000000)⟩, ⟨36, true, (71679/500000)⟩, ⟨26, true, (48981/250000)⟩, ⟨18, true, (137961/1000000)⟩, ⟨14, true, (147577/1000000)⟩, ⟨148, true, (428/3125)⟩, ⟨489, true, (22169/200000)⟩, ⟨234, true, (125269/1000000)⟩, ⟨169, true, (342039/1000000)⟩, ⟨149, true, (403349/1000000)⟩, ⟨145, true, (177543/500000)⟩, ⟨389, true, (436341/1000000)⟩, ⟨378, true, (67901/200000)⟩, ⟨139, true, (401159/1000000)⟩, ⟨349, true, (19101/40000)⟩, ⟨347, true, (370023/1000000)⟩, ⟨134, true, (28273/62500)⟩, ⟨249, true, (142821/200000)⟩, ⟨247, true, (420603/1000000)⟩, ⟨124, true, (7969/15625)⟩, ⟨245, true, (97451/250000)⟩, ⟨89, true, (452883/1000000)⟩, ⟨58, true, (451333/1000000)⟩, ⟨39, true, (206681/500000)⟩, ⟨35, true, (244271/500000)⟩, ⟨25, true, (47833/125000)⟩, ⟨578, true, (17389/100000)⟩, ⟨478, true, (1297/12500)⟩, ⟨457, true, (84543/500000)⟩, ⟨37, true, (53939/250000)⟩, ⟨347, false, (522143/1000000)⟩, ⟨67, true, (32063/200000)⟩, ⟨146, false, (46287/125000)⟩, ⟨467, false, (25863/100000)⟩, ⟨27, false, (108351/250000)⟩, ⟨17, true, (49203/500000)⟩, ⟨569, true, (71661/500000)⟩, ⟨368, true, (65507/500000)⟩, ⟨67, false, (17991/50000)⟩, ⟨179, true, (134403/1000000)⟩, ⟨467, true, (161519/1000000)⟩, ⟨146, true, (194641/1000000)⟩, ⟨145, false, (276983/500000)⟩, ⟨134, false, (323097/500000)⟩, ⟨47, false, (50989/125000)⟩, ⟨129, true, (6697/40000)⟩, ⟨269, true, (88021/250000)⟩, ⟨239, true, (50079/125000)⟩, ⟨237, true, (26829/125000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 48, 49, 50, 55, 56, 57, 58, 61, 62, 64, 65, 66, 67, 69, 71, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 14, [26, 93, 76, 32, 25, 94, 67], ⟨127, true, (177007/1000000)⟩⟩, ⟨.polynomial 15, [24, 94, 77, 32, 23, 95, 68], ⟨137, true, (17669/100000)⟩⟩, ⟨.polynomial 17, [90, 30, 55, 5, 26, 92, 71], ⟨469, true, (27133/100000)⟩⟩, ⟨.polynomial 83, [18, 17, 83, 29, 23, 91, 66], ⟨136, true, (36391/250000)⟩⟩, ⟨.polynomial 84, [31, 83, 81, 59, 89, 26, 67], ⟨357, true, (45479/250000)⟩⟩, ⟨.polynomial 63, [16, 84, 81, 35, 47, 26, 65], ⟨47, true, (35927/250000)⟩⟩, ⟨.polynomial 64, [99, 22, 78, 17, 98, 82, 55], ⟨79, true, (54051/500000)⟩⟩, ⟨.polynomial 26, [86, 33, 91, 30, 61, 83, 65], ⟨237, true, (22023/100000)⟩⟩]
def state62 : List Endpoint := [⟨237, true, (22023/100000)⟩, ⟨79, true, (54051/500000)⟩, ⟨47, true, (35927/250000)⟩, ⟨357, true, (45479/250000)⟩, ⟨136, true, (36391/250000)⟩, ⟨469, true, (27133/100000)⟩, ⟨137, true, (17669/100000)⟩, ⟨127, true, (177007/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 27, [79, 34, 92, 56, 61, 84, 66], ⟨267, true, (170743/1000000)⟩⟩, ⟨.polynomial 65, [80, 26, 81, 57, 52, 85, 67], ⟨567, true, (111979/1000000)⟩⟩, ⟨.polynomial 111, [106, 7, 62, 16, 101, 98, 49], ⟨29, true, (19943/125000)⟩⟩, ⟨.polynomial 66, [100, 8, 29, 99, 65, 86, 72], ⟨346, true, (23519/200000)⟩⟩, ⟨.polynomial 112, [108, 12, 103, 37, 1, 88, 63], ⟨129, true, (34557/200000)⟩⟩, ⟨.polynomial 29, [15, 59, 26, 12, 96, 89, 76], ⟨178, true, (22531/200000)⟩⟩, ⟨.polynomial 85, [40, 104, 25, 18, 110, 89, 84], ⟨168, true, (107299/1000000)⟩⟩, ⟨.polynomial 105, [31, 59, 35, 90, 36, 0, 65], ⟨689, true, (54701/250000)⟩⟩]
def state63 : List Endpoint := [⟨689, true, (54701/250000)⟩, ⟨168, true, (107299/1000000)⟩, ⟨178, true, (22531/200000)⟩, ⟨129, true, (34557/200000)⟩, ⟨346, true, (23519/200000)⟩, ⟨29, true, (19943/125000)⟩, ⟨567, true, (111979/1000000)⟩, ⟨267, true, (170743/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 33, [25, 22, 104], ⟨24, true, (54927/125000)⟩⟩, ⟨.polynomial 35, [86, 107, 21], ⟨26, false, (360911/1000000)⟩⟩, ⟨.polynomial 36, [26, 24, 6], ⟨34, true, (82289/200000)⟩⟩, ⟨.polynomial 68, [55, 12, 98], ⟨39, true, (208429/500000)⟩⟩, ⟨.polynomial 69, [14, 113, 55], ⟨45, true, (202897/500000)⟩⟩, ⟨.polynomial 37, [15, 14, 21], ⟨49, true, (214763/500000)⟩⟩, ⟨.polynomial 106, [115, 60, 12], ⟨56, true, (182647/500000)⟩⟩, ⟨.polynomial 38, [15, 107, 102], ⟨239, true, (40623/100000)⟩⟩]
def state64 : List Endpoint := [⟨239, true, (40623/100000)⟩, ⟨56, true, (182647/500000)⟩, ⟨49, true, (214763/500000)⟩, ⟨45, true, (202897/500000)⟩, ⟨39, true, (208429/500000)⟩, ⟨34, true, (82289/200000)⟩, ⟨26, false, (360911/1000000)⟩, ⟨24, true, (54927/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 71, [112, 29, 72], ⟨124, true, (20809/40000)⟩⟩, ⟨.polynomial 40, [113, 16, 72], ⟨247, true, (212631/500000)⟩⟩, ⟨.polynomial 107, [114, 79, 23], ⟨249, true, (358207/500000)⟩⟩, ⟨.polynomial 108, [32, 31, 12], ⟨128, true, (230777/500000)⟩⟩, ⟨.polynomial 43, [19, 112, 99], ⟨269, true, (356743/1000000)⟩⟩, ⟨.polynomial 113, [33, 0, 13], ⟨289, true, (348609/500000)⟩⟩, ⟨.polynomial 95, [18, 26, 78], ⟨134, true, (2289/5000)⟩⟩, ⟨.polynomial 96, [26, 29, 105], ⟨135, true, (225803/500000)⟩⟩]
def state65 : List Endpoint := [⟨135, true, (225803/500000)⟩, ⟨134, true, (2289/5000)⟩, ⟨289, true, (348609/500000)⟩, ⟨269, true, (356743/1000000)⟩, ⟨128, true, (230777/500000)⟩, ⟨249, true, (358207/500000)⟩, ⟨247, true, (212631/500000)⟩, ⟨124, true, (20809/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨135, true, (225803/500000)⟩, ⟨134, true, (2289/5000)⟩, ⟨289, true, (348609/500000)⟩, ⟨269, true, (356743/1000000)⟩, ⟨128, true, (230777/500000)⟩, ⟨249, true, (358207/500000)⟩, ⟨247, true, (212631/500000)⟩, ⟨124, true, (20809/40000)⟩, ⟨239, true, (40623/100000)⟩, ⟨56, true, (182647/500000)⟩, ⟨49, true, (214763/500000)⟩, ⟨45, true, (202897/500000)⟩, ⟨39, true, (208429/500000)⟩, ⟨34, true, (82289/200000)⟩, ⟨26, false, (360911/1000000)⟩, ⟨24, true, (54927/125000)⟩, ⟨689, true, (54701/250000)⟩, ⟨168, true, (107299/1000000)⟩, ⟨178, true, (22531/200000)⟩, ⟨129, true, (34557/200000)⟩, ⟨346, true, (23519/200000)⟩, ⟨567, true, (111979/1000000)⟩, ⟨267, true, (170743/1000000)⟩, ⟨237, true, (22023/100000)⟩, ⟨79, true, (54051/500000)⟩, ⟨47, true, (35927/250000)⟩, ⟨357, true, (45479/250000)⟩, ⟨136, true, (36391/250000)⟩, ⟨137, true, (17669/100000)⟩, ⟨127, true, (177007/1000000)⟩, ⟨479, true, (44429/250000)⟩, ⟨589, true, (2723/25000)⟩, ⟨248, true, (108479/1000000)⟩, ⟨48, true, (67659/500000)⟩, ⟨268, true, (121671/1000000)⟩, ⟨126, true, (29073/125000)⟩, ⟨46, true, (37623/250000)⟩, ⟨568, true, (178889/1000000)⟩, ⟨26, true, (48981/250000)⟩, ⟨18, true, (137961/1000000)⟩, ⟨14, true, (147577/1000000)⟩, ⟨148, true, (428/3125)⟩, ⟨489, true, (22169/200000)⟩, ⟨145, true, (177543/500000)⟩, ⟨378, true, (67901/200000)⟩, ⟨245, true, (97451/250000)⟩, ⟨58, true, (451333/1000000)⟩, ⟨25, true, (47833/125000)⟩, ⟨578, true, (17389/100000)⟩, ⟨478, true, (1297/12500)⟩, ⟨457, true, (84543/500000)⟩, ⟨347, false, (522143/1000000)⟩, ⟨467, false, (25863/100000)⟩, ⟨27, false, (108351/250000)⟩, ⟨17, true, (49203/500000)⟩, ⟨67, false, (17991/50000)⟩, ⟨179, true, (134403/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 49, 51, 59, 61, 64, 65, 66, 67, 69, 72, 73, 74, 77, 78, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 97, [76, 30, 56], ⟨149, true, (405119/1000000)⟩⟩, ⟨.polynomial 72, [75, 49, 19], ⟨158, true, (75909/200000)⟩⟩, ⟨.polynomial 87, [54, 57], ⟨47, false, (79791/200000)⟩⟩, ⟨.polynomial 98, [46], ⟨134, false, (322457/500000)⟩⟩, ⟨.polynomial 98, [5], ⟨145, false, (2711/5000)⟩⟩, ⟨.polynomial 99, [5], ⟨345, false, (274197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 40, 95, 44, 17, 51, 84], ⟨456, true, (207077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 41, 96, 45, 47, 14, 48], ⟨146, true, (20113/100000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (20113/100000)⟩, ⟨456, true, (207077/1000000)⟩, ⟨345, false, (274197/500000)⟩, ⟨145, false, (2711/5000)⟩, ⟨134, false, (322457/500000)⟩, ⟨47, false, (79791/200000)⟩, ⟨158, true, (75909/200000)⟩, ⟨149, true, (405119/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 42, 97, 46, 33, 14, 57], ⟨467, true, (164151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [78, 43, 98, 47, 19, 14, 51], ⟨469, true, (55211/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 44, 99, 48, 64, 39, 28], ⟨167, true, (28989/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [78, 61, 103, 36, 101, 10, 84], ⟨179, true, (33767/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [70, 3, 34, 99, 65, 9], ⟨67, false, (356037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [71, 4, 35, 100, 101, 95, 57], ⟨368, true, (657/5000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [72, 5, 36, 101, 98, 91, 86], ⟨569, true, (72071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, false⟩, [78, 5, 18, 102, 85, 25], ⟨46, false, (36297/125000)⟩⟩]
def state67 : List Endpoint := [⟨46, false, (36297/125000)⟩, ⟨569, true, (72071/500000)⟩, ⟨368, true, (657/5000)⟩, ⟨67, false, (356037/1000000)⟩, ⟨179, true, (33767/250000)⟩, ⟨167, true, (28989/250000)⟩, ⟨469, true, (55211/200000)⟩, ⟨467, true, (164151/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [79, 6, 19, 103, 111, 56, 106], ⟨16, true, (115213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [80, 7, 20, 104, 80], ⟨269, false, (6343/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [81, 8, 21, 105, 81], ⟨469, false, (6668/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [82, 9, 22, 106, 80, 61], ⟨689, false, (95409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [83, 50, 103, 26, 115, 60, 110], ⟨17, true, (9879/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 92, 104, 43, 35, 89], ⟨27, false, (1723/4000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [4, 93, 105, 44, 109, 3], ⟨467, false, (63321/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [5, 94, 106, 45, 28, 13], ⟨479, true, (45473/250000)⟩⟩]
def state68 : List Endpoint := [⟨479, true, (45473/250000)⟩, ⟨467, false, (63321/250000)⟩, ⟨27, false, (1723/4000)⟩, ⟨17, true, (9879/100000)⟩, ⟨689, false, (95409/250000)⟩, ⟨469, false, (6668/15625)⟩, ⟨269, false, (6343/12500)⟩, ⟨16, true, (115213/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 95, 107, 46, 26, 40], ⟨789, true, (83941/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [76, 16, 106, 45, 21, 101], ⟨146, false, (363857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 100, 102, 76, 41, 73, 121], ⟨27, true, (101051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 101, 103, 77, 63, 36, 10], ⟨67, true, (82079/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [23, 102, 104, 78, 61, 74, 67], ⟨78, true, (95173/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 103, 105, 79, 23, 25], ⟨347, false, (517741/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [89, 18, 6, 106, 43, 124, 42], ⟨37, true, (110027/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [90, 19, 7, 107, 106, 48, 47], ⟨678, true, (23569/200000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (23569/200000)⟩, ⟨37, true, (110027/500000)⟩, ⟨347, false, (517741/1000000)⟩, ⟨78, true, (95173/500000)⟩, ⟨67, true, (82079/500000)⟩, ⟨27, true, (101051/500000)⟩, ⟨146, false, (363857/1000000)⟩, ⟨789, true, (83941/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨678, true, (23569/200000)⟩, ⟨37, true, (110027/500000)⟩, ⟨347, false, (517741/1000000)⟩, ⟨78, true, (95173/500000)⟩, ⟨67, true, (82079/500000)⟩, ⟨27, true, (101051/500000)⟩, ⟨146, false, (363857/1000000)⟩, ⟨789, true, (83941/500000)⟩, ⟨479, true, (45473/250000)⟩, ⟨467, false, (63321/250000)⟩, ⟨27, false, (1723/4000)⟩, ⟨17, true, (9879/100000)⟩, ⟨689, false, (95409/250000)⟩, ⟨469, false, (6668/15625)⟩, ⟨269, false, (6343/12500)⟩, ⟨46, false, (36297/125000)⟩, ⟨569, true, (72071/500000)⟩, ⟨368, true, (657/5000)⟩, ⟨67, false, (356037/1000000)⟩, ⟨179, true, (33767/250000)⟩, ⟨167, true, (28989/250000)⟩, ⟨469, true, (55211/200000)⟩, ⟨467, true, (164151/1000000)⟩, ⟨146, true, (20113/100000)⟩, ⟨456, true, (207077/1000000)⟩, ⟨145, false, (2711/5000)⟩, ⟨134, false, (322457/500000)⟩, ⟨47, false, (79791/200000)⟩, ⟨158, true, (75909/200000)⟩, ⟨289, true, (348609/500000)⟩, ⟨269, true, (356743/1000000)⟩, ⟨128, true, (230777/500000)⟩, ⟨239, true, (40623/100000)⟩, ⟨689, true, (54701/250000)⟩, ⟨178, true, (22531/200000)⟩, ⟨129, true, (34557/200000)⟩, ⟨346, true, (23519/200000)⟩, ⟨567, true, (111979/1000000)⟩, ⟨267, true, (170743/1000000)⟩, ⟨237, true, (22023/100000)⟩, ⟨79, true, (54051/500000)⟩, ⟨357, true, (45479/250000)⟩, ⟨136, true, (36391/250000)⟩, ⟨137, true, (17669/100000)⟩, ⟨589, true, (2723/25000)⟩, ⟨248, true, (108479/1000000)⟩, ⟨126, true, (29073/125000)⟩, ⟨46, true, (37623/250000)⟩, ⟨568, true, (178889/1000000)⟩, ⟨148, true, (428/3125)⟩, ⟨489, true, (22169/200000)⟩, ⟨145, true, (177543/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 34, 35, 36, 40, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 63, 64, 67, 68, 69, 73, 74, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [52, 66, 19, 20, 51, 24, 72], ⟨457, true, (2129/12500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [53, 67, 20, 21, 50, 71, 51], ⟨478, true, (104967/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [54, 68, 21, 22, 30, 50, 46], ⟨578, true, (44051/250000)⟩⟩, ⟨.polynomial 48, [8, 90, 83], ⟨25, true, (194051/500000)⟩⟩, ⟨.polynomial 73, [5, 91, 45], ⟨35, true, (49497/100000)⟩⟩, ⟨.polynomial 100, [92, 9, 42], ⟨56, true, (369137/1000000)⟩⟩, ⟨.polynomial 75, [93, 9, 3], ⟨58, true, (9191/20000)⟩⟩, ⟨.polynomial 52, [11, 47, 73], ⟨69, true, (18263/50000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (18263/50000)⟩, ⟨58, true, (9191/20000)⟩, ⟨56, true, (369137/1000000)⟩, ⟨35, true, (49497/100000)⟩, ⟨25, true, (194051/500000)⟩, ⟨578, true, (44051/250000)⟩, ⟨478, true, (104967/1000000)⟩, ⟨457, true, (2129/12500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 53, [11, 48, 15], ⟨89, true, (46633/100000)⟩⟩, ⟨.polynomial 54, [91, 90, 33], ⟨245, true, (393077/1000000)⟩⟩, ⟨.polynomial 76, [92, 56, 33], ⟨124, true, (263357/500000)⟩⟩, ⟨.polynomial 55, [93, 49, 33], ⟨247, true, (213947/500000)⟩⟩, ⟨.polynomial 88, [94, 42, 33], ⟨249, true, (362899/500000)⟩⟩, ⟨.polynomial 89, [49, 55, 36], ⟨134, true, (464289/1000000)⟩⟩, ⟨.polynomial 57, [50, 90, 36], ⟨347, true, (187373/500000)⟩⟩, ⟨.polynomial 58, [51, 90, 36], ⟨349, true, (9733/20000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (9733/20000)⟩, ⟨347, true, (187373/500000)⟩, ⟨134, true, (464289/1000000)⟩, ⟨249, true, (362899/500000)⟩, ⟨247, true, (213947/500000)⟩, ⟨124, true, (263357/500000)⟩, ⟨245, true, (393077/1000000)⟩, ⟨89, true, (46633/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 78, [59, 90, 35], ⟨139, true, (202379/500000)⟩⟩, ⟨.polynomial 59, [93, 34, 17], ⟨378, true, (68449/200000)⟩⟩, ⟨.polynomial 0, [35, 93, 51], ⟨389, true, (110801/250000)⟩⟩, ⟨.polynomial 60, [18, 90, 88], ⟨145, true, (2227/6250)⟩⟩, ⟨.polynomial 1, [91, 28, 39], ⟨149, true, (10249/25000)⟩⟩, ⟨.polynomial 79, [41, 40, 87], ⟨169, true, (43003/125000)⟩⟩, ⟨.polynomial 80, [56, 41, 29], ⟨189, true, (83121/200000)⟩⟩, ⟨.polynomial 61, [106, 10, 55, 68, 79], ⟨234, true, (127287/1000000)⟩⟩]
def state72 : List Endpoint := [⟨234, true, (127287/1000000)⟩, ⟨189, true, (83121/200000)⟩, ⟨169, true, (43003/125000)⟩, ⟨149, true, (10249/25000)⟩, ⟨145, true, (2227/6250)⟩, ⟨389, true, (110801/250000)⟩, ⟨378, true, (68449/200000)⟩, ⟨139, true, (202379/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 5, [69, 96, 11, 97, 83], ⟨489, true, (56223/500000)⟩⟩, ⟨.polynomial 90, [48, 0, 4, 95, 38], ⟨148, true, (2224/15625)⟩⟩, ⟨.polynomial 7, [116, 5, 111, 15, 83], ⟨14, true, (151343/1000000)⟩⟩, ⟨.polynomial 81, [117, 4, 112, 58, 84], ⟨18, true, (141727/1000000)⟩⟩, ⟨.polynomial 102, [75, 58, 20, 110, 41], ⟨26, true, (205403/1000000)⟩⟩, ⟨.polynomial 91, [113, 104, 21, 46, 41], ⟨36, true, (18553/125000)⟩⟩, ⟨.polynomial 103, [24, 100, 114, 54, 45], ⟨568, true, (92273/500000)⟩⟩, ⟨.polynomial 92, [115, 52, 23, 101, 43], ⟨46, true, (3907/25000)⟩⟩]
def state73 : List Endpoint := [⟨46, true, (3907/25000)⟩, ⟨568, true, (92273/500000)⟩, ⟨36, true, (18553/125000)⟩, ⟨26, true, (205403/1000000)⟩, ⟨18, true, (141727/1000000)⟩, ⟨14, true, (151343/1000000)⟩, ⟨148, true, (2224/15625)⟩, ⟨489, true, (56223/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 93, [114, 10, 62, 55, 45], ⟨126, true, (48621/200000)⟩⟩, ⟨.polynomial 104, [115, 66, 63, 103, 46], ⟨268, true, (62713/500000)⟩⟩, ⟨.polynomial 110, [118, 9, 25, 104, 46], ⟨48, true, (1763/12500)⟩⟩, ⟨.polynomial 10, [118, 10, 64, 112, 90], ⟨248, true, (13641/125000)⟩⟩, ⟨.polynomial 13, [115, 11, 65, 108, 94], ⟨589, true, (109771/1000000)⟩⟩, ⟨.polynomial 94, [24, 103, 115, 58, 51], ⟨479, true, (45903/250000)⟩⟩, ⟨.polynomial 14, [27, 125, 109, 34, 26, 126, 100], ⟨127, true, (180973/1000000)⟩⟩, ⟨.polynomial 15, [25, 126, 110, 34, 24, 127, 101], ⟨137, true, (899/5000)⟩⟩]
def state74 : List Endpoint := [⟨137, true, (899/5000)⟩, ⟨127, true, (180973/1000000)⟩, ⟨479, true, (45903/250000)⟩, ⟨589, true, (109771/1000000)⟩, ⟨248, true, (13641/125000)⟩, ⟨48, true, (1763/12500)⟩, ⟨268, true, (62713/500000)⟩, ⟨126, true, (48621/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨137, true, (899/5000)⟩, ⟨127, true, (180973/1000000)⟩, ⟨479, true, (45903/250000)⟩, ⟨589, true, (109771/1000000)⟩, ⟨248, true, (13641/125000)⟩, ⟨48, true, (1763/12500)⟩, ⟨268, true, (62713/500000)⟩, ⟨126, true, (48621/200000)⟩, ⟨46, true, (3907/25000)⟩, ⟨568, true, (92273/500000)⟩, ⟨36, true, (18553/125000)⟩, ⟨26, true, (205403/1000000)⟩, ⟨18, true, (141727/1000000)⟩, ⟨14, true, (151343/1000000)⟩, ⟨148, true, (2224/15625)⟩, ⟨489, true, (56223/500000)⟩, ⟨234, true, (127287/1000000)⟩, ⟨169, true, (43003/125000)⟩, ⟨149, true, (10249/25000)⟩, ⟨145, true, (2227/6250)⟩, ⟨389, true, (110801/250000)⟩, ⟨378, true, (68449/200000)⟩, ⟨139, true, (202379/500000)⟩, ⟨349, true, (9733/20000)⟩, ⟨347, true, (187373/500000)⟩, ⟨134, true, (464289/1000000)⟩, ⟨249, true, (362899/500000)⟩, ⟨247, true, (213947/500000)⟩, ⟨124, true, (263357/500000)⟩, ⟨245, true, (393077/1000000)⟩, ⟨89, true, (46633/100000)⟩, ⟨69, true, (18263/50000)⟩, ⟨58, true, (9191/20000)⟩, ⟨25, true, (194051/500000)⟩, ⟨578, true, (44051/250000)⟩, ⟨478, true, (104967/1000000)⟩, ⟨457, true, (2129/12500)⟩, ⟨37, true, (110027/500000)⟩, ⟨347, false, (517741/1000000)⟩, ⟨67, true, (82079/500000)⟩, ⟨146, false, (363857/1000000)⟩, ⟨467, false, (63321/250000)⟩, ⟨27, false, (1723/4000)⟩, ⟨17, true, (9879/100000)⟩, ⟨569, true, (72071/500000)⟩, ⟨368, true, (657/5000)⟩, ⟨67, false, (356037/1000000)⟩, ⟨179, true, (33767/250000)⟩, ⟨467, true, (164151/1000000)⟩, ⟨146, true, (20113/100000)⟩, ⟨145, false, (2711/5000)⟩, ⟨134, false, (322457/500000)⟩, ⟨47, false, (79791/200000)⟩, ⟨289, true, (348609/500000)⟩, ⟨269, true, (356743/1000000)⟩, ⟨239, true, (40623/100000)⟩, ⟨129, true, (34557/200000)⟩, ⟨237, true, (22023/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 41, 42, 44, 46, 49, 50, 51, 56, 57, 58, 59, 62, 63, 65, 66, 67, 69, 70, 72, 75, 79, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 17, [88, 30, 54, 5, 26, 90, 70], ⟨469, true, (140017/500000)⟩⟩, ⟨.polynomial 83, [18, 17, 82, 29, 23, 89, 65], ⟨136, true, (148793/1000000)⟩⟩, ⟨.polynomial 84, [31, 82, 80, 59, 87, 26, 66], ⟨357, true, (184361/1000000)⟩⟩, ⟨.polynomial 64, [96, 21, 76, 16, 95, 80, 53], ⟨79, true, (28057/250000)⟩⟩, ⟨.polynomial 26, [84, 32, 88, 29, 59, 81, 64], ⟨237, true, (112879/500000)⟩⟩, ⟨.polynomial 27, [77, 33, 89, 54, 59, 82, 65], ⟨267, true, (87621/500000)⟩⟩, ⟨.polynomial 65, [78, 25, 79, 55, 50, 83, 66], ⟨567, true, (1417/12500)⟩⟩, ⟨.polynomial 111, [103, 6, 63, 15, 98, 95, 47], ⟨29, true, (84779/500000)⟩⟩]
def state75 : List Endpoint := [⟨29, true, (84779/500000)⟩, ⟨567, true, (1417/12500)⟩, ⟨267, true, (87621/500000)⟩, ⟨237, true, (112879/500000)⟩, ⟨79, true, (28057/250000)⟩, ⟨357, true, (184361/1000000)⟩, ⟨136, true, (148793/1000000)⟩, ⟨469, true, (140017/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 66, [97, 7, 28, 96, 63, 84, 70], ⟨346, true, (119841/1000000)⟩⟩, ⟨.polynomial 112, [105, 11, 100, 36, 1, 86, 61], ⟨129, true, (182073/1000000)⟩⟩, ⟨.polynomial 29, [14, 57, 25, 11, 63, 87, 74], ⟨178, true, (114011/1000000)⟩⟩, ⟨.polynomial 85, [39, 101, 24, 17, 107, 87, 82], ⟨168, true, (111037/1000000)⟩⟩, ⟨.polynomial 105, [30, 57, 34, 88, 35, 0, 63], ⟨689, true, (56421/250000)⟩⟩, ⟨.polynomial 114, [26, 85, 90, 44, 56, 12, 71], ⟨47, true, (147147/1000000)⟩⟩, ⟨.polynomial 33, [25, 22, 102], ⟨24, true, (454683/1000000)⟩⟩, ⟨.polynomial 35, [85, 105, 21], ⟨26, false, (89289/250000)⟩⟩]
def state76 : List Endpoint := [⟨26, false, (89289/250000)⟩, ⟨24, true, (454683/1000000)⟩, ⟨47, true, (147147/1000000)⟩, ⟨689, true, (56421/250000)⟩, ⟨168, true, (111037/1000000)⟩, ⟨178, true, (114011/1000000)⟩, ⟨129, true, (182073/1000000)⟩, ⟨346, true, (119841/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 35, [27, 106, 22], ⟨28, true, (423829/1000000)⟩⟩, ⟨.polynomial 36, [27, 25, 8], ⟨34, true, (84909/200000)⟩⟩, ⟨.polynomial 68, [55, 14, 98], ⟨39, true, (212641/500000)⟩⟩, ⟨.polynomial 69, [5, 112, 55], ⟨45, true, (410467/1000000)⟩⟩, ⟨.polynomial 37, [6, 16, 22], ⟨49, true, (442987/1000000)⟩⟩, ⟨.polynomial 106, [114, 60, 14], ⟨56, true, (185259/500000)⟩⟩, ⟨.polynomial 38, [17, 106, 102], ⟨239, true, (205879/500000)⟩⟩, ⟨.polynomial 71, [111, 30, 72], ⟨124, true, (107447/200000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (107447/200000)⟩, ⟨239, true, (205879/500000)⟩, ⟨56, true, (185259/500000)⟩, ⟨49, true, (442987/1000000)⟩, ⟨45, true, (410467/1000000)⟩, ⟨39, true, (212641/500000)⟩, ⟨34, true, (84909/200000)⟩, ⟨28, true, (423829/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 40, [112, 18, 72], ⟨247, true, (432393/1000000)⟩⟩, ⟨.polynomial 107, [113, 79, 24], ⟨249, true, (729777/1000000)⟩⟩, ⟨.polynomial 43, [20, 110, 98], ⟨269, true, (180621/500000)⟩⟩, ⟨.polynomial 113, [33, 0, 14], ⟨289, true, (22261/31250)⟩⟩, ⟨.polynomial 95, [19, 26, 77], ⟨134, true, (117441/250000)⟩⟩, ⟨.polynomial 96, [26, 29, 104], ⟨135, true, (457161/1000000)⟩⟩, ⟨.polynomial 97, [107, 32, 77], ⟨149, true, (2573/6250)⟩⟩, ⟨.polynomial 72, [106, 65, 20], ⟨158, true, (76643/200000)⟩⟩]
def state78 : List Endpoint := [⟨158, true, (76643/200000)⟩, ⟨149, true, (2573/6250)⟩, ⟨135, true, (457161/1000000)⟩, ⟨134, true, (117441/250000)⟩, ⟨289, true, (22261/31250)⟩, ⟨269, true, (180621/500000)⟩, ⟨249, true, (729777/1000000)⟩, ⟨247, true, (432393/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨158, true, (76643/200000)⟩, ⟨149, true, (2573/6250)⟩, ⟨135, true, (457161/1000000)⟩, ⟨134, true, (117441/250000)⟩, ⟨289, true, (22261/31250)⟩, ⟨269, true, (180621/500000)⟩, ⟨249, true, (729777/1000000)⟩, ⟨247, true, (432393/1000000)⟩, ⟨124, true, (107447/200000)⟩, ⟨239, true, (205879/500000)⟩, ⟨56, true, (185259/500000)⟩, ⟨49, true, (442987/1000000)⟩, ⟨45, true, (410467/1000000)⟩, ⟨39, true, (212641/500000)⟩, ⟨34, true, (84909/200000)⟩, ⟨28, true, (423829/1000000)⟩, ⟨26, false, (89289/250000)⟩, ⟨24, true, (454683/1000000)⟩, ⟨47, true, (147147/1000000)⟩, ⟨689, true, (56421/250000)⟩, ⟨168, true, (111037/1000000)⟩, ⟨178, true, (114011/1000000)⟩, ⟨129, true, (182073/1000000)⟩, ⟨346, true, (119841/1000000)⟩, ⟨567, true, (1417/12500)⟩, ⟨267, true, (87621/500000)⟩, ⟨237, true, (112879/500000)⟩, ⟨79, true, (28057/250000)⟩, ⟨357, true, (184361/1000000)⟩, ⟨136, true, (148793/1000000)⟩, ⟨137, true, (899/5000)⟩, ⟨127, true, (180973/1000000)⟩, ⟨479, true, (45903/250000)⟩, ⟨589, true, (109771/1000000)⟩, ⟨248, true, (13641/125000)⟩, ⟨48, true, (1763/12500)⟩, ⟨268, true, (62713/500000)⟩, ⟨126, true, (48621/200000)⟩, ⟨46, true, (3907/25000)⟩, ⟨568, true, (92273/500000)⟩, ⟨26, true, (205403/1000000)⟩, ⟨18, true, (141727/1000000)⟩, ⟨14, true, (151343/1000000)⟩, ⟨148, true, (2224/15625)⟩, ⟨489, true, (56223/500000)⟩, ⟨145, true, (2227/6250)⟩, ⟨378, true, (68449/200000)⟩, ⟨245, true, (393077/1000000)⟩, ⟨58, true, (9191/20000)⟩, ⟨25, true, (194051/500000)⟩, ⟨478, true, (104967/1000000)⟩, ⟨457, true, (2129/12500)⟩, ⟨347, false, (517741/1000000)⟩, ⟨467, false, (63321/250000)⟩, ⟨27, false, (1723/4000)⟩, ⟨17, true, (9879/100000)⟩, ⟨67, false, (356037/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 51, 53, 61, 64, 65, 67, 68, 70, 73, 74, 75, 78, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 87, [53, 56], ⟨47, false, (97123/250000)⟩⟩, ⟨.polynomial 98, [46], ⟨134, false, (4023/6250)⟩⟩, ⟨.polynomial 98, [5], ⟨145, false, (132559/250000)⟩⟩, ⟨.polynomial 99, [5], ⟨345, false, (542839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 40, 93, 44, 16, 51, 82], ⟨456, true, (26333/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 41, 94, 45, 47, 13, 48], ⟨146, true, (26013/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 42, 95, 46, 24, 13, 56], ⟨467, true, (83531/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [76, 43, 96, 47, 18, 13, 51], ⟨469, true, (14211/50000)⟩⟩]
def state79 : List Endpoint := [⟨469, true, (14211/50000)⟩, ⟨467, true, (83531/500000)⟩, ⟨146, true, (26013/125000)⟩, ⟨456, true, (26333/125000)⟩, ⟨345, false, (542839/1000000)⟩, ⟨145, false, (132559/250000)⟩, ⟨134, false, (4023/6250)⟩, ⟨47, false, (97123/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 44, 97, 48, 63, 39, 29], ⟨167, true, (47/400)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 60, 100, 27, 99, 10, 82], ⟨179, true, (8497/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [68, 3, 35, 97, 64, 9], ⟨67, false, (87811/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [69, 4, 36, 98, 99, 93, 57], ⟨368, true, (131827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [70, 5, 37, 99, 96, 89, 84], ⟨569, true, (145049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, false⟩, [76, 5, 18, 100, 83, 24], ⟨46, false, (142703/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [77, 6, 19, 101, 108, 56, 104], ⟨16, true, (23409/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [78, 7, 20, 102, 78], ⟨269, false, (19971/40000)⟩⟩]
def state80 : List Endpoint := [⟨269, false, (19971/40000)⟩, ⟨16, true, (23409/200000)⟩, ⟨46, false, (142703/500000)⟩, ⟨569, true, (145049/1000000)⟩, ⟨368, true, (131827/1000000)⟩, ⟨67, false, (87811/250000)⟩, ⟨179, true, (8497/62500)⟩, ⟨167, true, (47/400)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [79, 8, 21, 103, 79], ⟨469, false, (422253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [80, 9, 22, 104, 78, 61], ⟨689, false, (375909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [81, 50, 101, 25, 112, 60, 108], ⟨17, true, (9919/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [3, 90, 102, 44, 66, 14, 96], ⟨457, true, (42703/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [4, 91, 103, 45, 107, 3], ⟨467, false, (30953/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [5, 92, 104, 46, 27, 13], ⟨479, true, (188877/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 93, 105, 47, 26, 41], ⟨789, true, (21841/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [75, 16, 104, 46, 21, 99], ⟨146, false, (17877/50000)⟩⟩]
def state81 : List Endpoint := [⟨146, false, (17877/50000)⟩, ⟨789, true, (21841/125000)⟩, ⟨479, true, (188877/1000000)⟩, ⟨467, false, (30953/125000)⟩, ⟨457, true, (42703/250000)⟩, ⟨17, true, (9919/100000)⟩, ⟨689, false, (375909/1000000)⟩, ⟨469, false, (422253/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 98, 100, 4, 41, 73, 118], ⟨27, true, (41639/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 99, 101, 5, 63, 35, 10], ⟨67, true, (2631/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [23, 100, 102, 6, 61, 74, 67], ⟨78, true, (1577/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 101, 103, 7, 23, 25], ⟨347, false, (64137/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [87, 18, 6, 104, 42, 121, 41], ⟨37, true, (224999/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [88, 19, 7, 105, 104, 49, 48], ⟨678, true, (120357/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [87, 101, 20, 21, 75, 25, 107], ⟨457, true, (171687/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [88, 102, 21, 22, 74, 106, 75], ⟨478, true, (53179/500000)⟩⟩]
def state82 : List Endpoint := [⟨478, true, (53179/500000)⟩, ⟨457, true, (171687/1000000)⟩, ⟨678, true, (120357/1000000)⟩, ⟨37, true, (224999/1000000)⟩, ⟨347, false, (64137/125000)⟩, ⟨78, true, (1577/8000)⟩, ⟨67, true, (2631/15625)⟩, ⟨27, true, (41639/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨478, true, (53179/500000)⟩, ⟨457, true, (171687/1000000)⟩, ⟨678, true, (120357/1000000)⟩, ⟨37, true, (224999/1000000)⟩, ⟨347, false, (64137/125000)⟩, ⟨78, true, (1577/8000)⟩, ⟨67, true, (2631/15625)⟩, ⟨27, true, (41639/200000)⟩, ⟨146, false, (17877/50000)⟩, ⟨789, true, (21841/125000)⟩, ⟨479, true, (188877/1000000)⟩, ⟨467, false, (30953/125000)⟩, ⟨17, true, (9919/100000)⟩, ⟨689, false, (375909/1000000)⟩, ⟨469, false, (422253/1000000)⟩, ⟨269, false, (19971/40000)⟩, ⟨46, false, (142703/500000)⟩, ⟨569, true, (145049/1000000)⟩, ⟨368, true, (131827/1000000)⟩, ⟨67, false, (87811/250000)⟩, ⟨179, true, (8497/62500)⟩, ⟨167, true, (47/400)⟩, ⟨469, true, (14211/50000)⟩, ⟨467, true, (83531/500000)⟩, ⟨146, true, (26013/125000)⟩, ⟨456, true, (26333/125000)⟩, ⟨145, false, (132559/250000)⟩, ⟨134, false, (4023/6250)⟩, ⟨47, false, (97123/250000)⟩, ⟨158, true, (76643/200000)⟩, ⟨289, true, (22261/31250)⟩, ⟨269, true, (180621/500000)⟩, ⟨239, true, (205879/500000)⟩, ⟨34, true, (84909/200000)⟩, ⟨28, true, (423829/1000000)⟩, ⟨26, false, (89289/250000)⟩, ⟨24, true, (454683/1000000)⟩, ⟨689, true, (56421/250000)⟩, ⟨129, true, (182073/1000000)⟩, ⟨346, true, (119841/1000000)⟩, ⟨567, true, (1417/12500)⟩, ⟨267, true, (87621/500000)⟩, ⟨237, true, (112879/500000)⟩, ⟨79, true, (28057/250000)⟩, ⟨357, true, (184361/1000000)⟩, ⟨136, true, (148793/1000000)⟩, ⟨137, true, (899/5000)⟩, ⟨589, true, (109771/1000000)⟩, ⟨248, true, (13641/125000)⟩, ⟨126, true, (48621/200000)⟩, ⟨46, true, (3907/25000)⟩, ⟨568, true, (92273/500000)⟩, ⟨14, true, (151343/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 36, 37, 41, 46, 47, 48, 49, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 69, 70, 71, 74, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [53, 66, 20, 21, 29, 51, 47], ⟨578, true, (35791/200000)⟩⟩, ⟨.polynomial 48, [8, 87, 81], ⟨25, true, (78839/200000)⟩⟩, ⟨.polynomial 73, [5, 88, 46], ⟨35, true, (12559/25000)⟩⟩, ⟨.polynomial 100, [89, 9, 43], ⟨56, true, (46843/125000)⟩⟩, ⟨.polynomial 75, [90, 9, 3], ⟨58, true, (11727/25000)⟩⟩, ⟨.polynomial 52, [11, 48, 71], ⟨69, true, (93403/250000)⟩⟩, ⟨.polynomial 53, [11, 49, 15], ⟨89, true, (484081/1000000)⟩⟩, ⟨.polynomial 54, [89, 88, 32], ⟨245, true, (49583/125000)⟩⟩]
def state83 : List Endpoint := [⟨245, true, (49583/125000)⟩, ⟨89, true, (484081/1000000)⟩, ⟨69, true, (93403/250000)⟩, ⟨58, true, (11727/25000)⟩, ⟨56, true, (46843/125000)⟩, ⟨35, true, (12559/25000)⟩, ⟨25, true, (78839/200000)⟩, ⟨578, true, (35791/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 76, [90, 57, 32], ⟨124, true, (544209/1000000)⟩⟩, ⟨.polynomial 55, [91, 50, 32], ⟨247, true, (54413/125000)⟩⟩, ⟨.polynomial 88, [92, 41, 32], ⟨249, true, (369231/500000)⟩⟩, ⟨.polynomial 89, [50, 56, 35], ⟨134, true, (238369/500000)⟩⟩, ⟨.polynomial 57, [51, 88, 35], ⟨347, true, (379903/1000000)⟩⟩, ⟨.polynomial 58, [52, 88, 35], ⟨349, true, (497061/1000000)⟩⟩, ⟨.polynomial 78, [60, 88, 34], ⟨139, true, (25547/62500)⟩⟩, ⟨.polynomial 59, [91, 33, 17], ⟨378, true, (10787/31250)⟩⟩]
def state84 : List Endpoint := [⟨378, true, (10787/31250)⟩, ⟨139, true, (25547/62500)⟩, ⟨349, true, (497061/1000000)⟩, ⟨347, true, (379903/1000000)⟩, ⟨134, true, (238369/500000)⟩, ⟨249, true, (369231/500000)⟩, ⟨247, true, (54413/125000)⟩, ⟨124, true, (544209/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 0, [34, 91, 53], ⟨389, true, (450511/1000000)⟩⟩, ⟨.polynomial 60, [18, 88, 86], ⟨145, true, (357687/1000000)⟩⟩, ⟨.polynomial 1, [89, 28, 38], ⟨149, true, (417829/1000000)⟩⟩, ⟨.polynomial 79, [40, 39, 85], ⟨169, true, (86613/250000)⟩⟩, ⟨.polynomial 115, [109, 13, 54, 105, 83], ⟨18, true, (18337/125000)⟩⟩, ⟨.polynomial 61, [104, 10, 53, 69, 77], ⟨234, true, (6481/50000)⟩⟩, ⟨.polynomial 116, [55, 93, 74, 9, 49], ⟨47, true, (75331/500000)⟩⟩, ⟨.polynomial 5, [71, 95, 12, 96, 82], ⟨489, true, (357/3125)⟩⟩]
def state85 : List Endpoint := [⟨489, true, (357/3125)⟩, ⟨47, true, (75331/500000)⟩, ⟨234, true, (6481/50000)⟩, ⟨18, true, (18337/125000)⟩, ⟨169, true, (86613/250000)⟩, ⟨149, true, (417829/1000000)⟩, ⟨145, true, (357687/1000000)⟩, ⟨389, true, (450511/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 90, [48, 0, 5, 94, 38], ⟨148, true, (148327/1000000)⟩⟩, ⟨.polynomial 7, [114, 6, 110, 16, 82], ⟨14, true, (155441/1000000)⟩⟩, ⟨.polynomial 102, [76, 57, 20, 108, 40], ⟨26, true, (107993/500000)⟩⟩, ⟨.polynomial 91, [111, 102, 21, 45, 40], ⟨36, true, (154029/1000000)⟩⟩, ⟨.polynomial 103, [24, 98, 112, 53, 44], ⟨568, true, (47689/250000)⟩⟩, ⟨.polynomial 92, [113, 51, 23, 99, 42], ⟨46, true, (162747/1000000)⟩⟩, ⟨.polynomial 93, [112, 10, 61, 54, 44], ⟨126, true, (12717/50000)⟩⟩, ⟨.polynomial 104, [113, 68, 62, 101, 45], ⟨268, true, (32317/250000)⟩⟩]
def state86 : List Endpoint := [⟨268, true, (32317/250000)⟩, ⟨126, true, (12717/50000)⟩, ⟨46, true, (162747/1000000)⟩, ⟨568, true, (47689/250000)⟩, ⟨36, true, (154029/1000000)⟩, ⟨26, true, (107993/500000)⟩, ⟨14, true, (155441/1000000)⟩, ⟨148, true, (148327/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 110, [116, 8, 25, 102, 45], ⟨48, true, (18503/125000)⟩⟩, ⟨.polynomial 10, [116, 9, 63, 110, 88], ⟨248, true, (11141/100000)⟩⟩, ⟨.polynomial 13, [113, 10, 64, 106, 92], ⟨589, true, (111947/1000000)⟩⟩, ⟨.polynomial 94, [24, 101, 113, 57, 50], ⟨479, true, (38099/200000)⟩⟩, ⟨.polynomial 14, [27, 122, 107, 34, 26, 123, 98], ⟨127, true, (185151/1000000)⟩⟩, ⟨.polynomial 15, [25, 123, 108, 34, 24, 124, 99], ⟨137, true, (183169/1000000)⟩⟩, ⟨.polynomial 117, [106, 15, 19, 124, 110, 50, 64], ⟨79, true, (58553/500000)⟩⟩, ⟨.polynomial 17, [121, 32, 70, 6, 28, 123, 103], ⟨469, true, (145217/500000)⟩⟩]
def state87 : List Endpoint := [⟨469, true, (145217/500000)⟩, ⟨79, true, (58553/500000)⟩, ⟨137, true, (183169/1000000)⟩, ⟨127, true, (185151/1000000)⟩, ⟨479, true, (38099/200000)⟩, ⟨589, true, (111947/1000000)⟩, ⟨248, true, (11141/100000)⟩, ⟨48, true, (18503/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨469, true, (145217/500000)⟩, ⟨79, true, (58553/500000)⟩, ⟨137, true, (183169/1000000)⟩, ⟨127, true, (185151/1000000)⟩, ⟨479, true, (38099/200000)⟩, ⟨589, true, (111947/1000000)⟩, ⟨248, true, (11141/100000)⟩, ⟨48, true, (18503/125000)⟩, ⟨268, true, (32317/250000)⟩, ⟨126, true, (12717/50000)⟩, ⟨46, true, (162747/1000000)⟩, ⟨568, true, (47689/250000)⟩, ⟨36, true, (154029/1000000)⟩, ⟨26, true, (107993/500000)⟩, ⟨14, true, (155441/1000000)⟩, ⟨148, true, (148327/1000000)⟩, ⟨489, true, (357/3125)⟩, ⟨234, true, (6481/50000)⟩, ⟨18, true, (18337/125000)⟩, ⟨169, true, (86613/250000)⟩, ⟨149, true, (417829/1000000)⟩, ⟨145, true, (357687/1000000)⟩, ⟨389, true, (450511/1000000)⟩, ⟨378, true, (10787/31250)⟩, ⟨139, true, (25547/62500)⟩, ⟨349, true, (497061/1000000)⟩, ⟨347, true, (379903/1000000)⟩, ⟨134, true, (238369/500000)⟩, ⟨247, true, (54413/125000)⟩, ⟨124, true, (544209/1000000)⟩, ⟨245, true, (49583/125000)⟩, ⟨69, true, (93403/250000)⟩, ⟨58, true, (11727/25000)⟩, ⟨35, true, (12559/25000)⟩, ⟨25, true, (78839/200000)⟩, ⟨478, true, (53179/500000)⟩, ⟨457, true, (171687/1000000)⟩, ⟨678, true, (120357/1000000)⟩, ⟨347, false, (64137/125000)⟩, ⟨67, true, (2631/15625)⟩, ⟨146, false, (17877/50000)⟩, ⟨467, false, (30953/125000)⟩, ⟨17, true, (9919/100000)⟩, ⟨569, true, (145049/1000000)⟩, ⟨368, true, (131827/1000000)⟩, ⟨67, false, (87811/250000)⟩, ⟨179, true, (8497/62500)⟩, ⟨467, true, (83531/500000)⟩, ⟨146, true, (26013/125000)⟩, ⟨145, false, (132559/250000)⟩, ⟨134, false, (4023/6250)⟩, ⟨47, false, (97123/250000)⟩, ⟨289, true, (22261/31250)⟩, ⟨269, true, (180621/500000)⟩, ⟨239, true, (205879/500000)⟩, ⟨26, false, (89289/250000)⟩, ⟨24, true, (454683/1000000)⟩, ⟨129, true, (182073/1000000)⟩, ⟨237, true, (112879/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 40, 41, 42, 44, 46, 48, 51, 52, 57, 58, 59, 60, 63, 64, 66, 67, 68, 70, 71, 72, 75, 76, 78, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 83, [19, 17, 81, 29, 24, 88, 64], ⟨136, true, (38087/250000)⟩⟩, ⟨.polynomial 84, [31, 81, 79, 59, 86, 27, 65], ⟨357, true, (18697/100000)⟩⟩, ⟨.polynomial 25, [35, 79, 0, 16, 94, 29, 51], ⟨37, true, (113269/500000)⟩⟩, ⟨.polynomial 26, [83, 32, 87, 30, 57, 80, 63], ⟨237, true, (23149/100000)⟩⟩, ⟨.polynomial 27, [76, 33, 88, 52, 57, 81, 64], ⟨267, true, (179923/1000000)⟩⟩, ⟨.polynomial 65, [77, 26, 78, 53, 48, 82, 65], ⟨567, true, (57427/500000)⟩⟩, ⟨.polynomial 111, [101, 6, 63, 16, 97, 94, 46], ⟨29, true, (45653/250000)⟩⟩, ⟨.polynomial 66, [96, 7, 29, 95, 61, 83, 69], ⟨346, true, (122307/1000000)⟩⟩]
def state88 : List Endpoint := [⟨346, true, (122307/1000000)⟩, ⟨29, true, (45653/250000)⟩, ⟨567, true, (57427/500000)⟩, ⟨267, true, (179923/1000000)⟩, ⟨237, true, (23149/100000)⟩, ⟨37, true, (113269/500000)⟩, ⟨357, true, (18697/100000)⟩, ⟨136, true, (38087/250000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 112, [103, 12, 99, 36, 1, 85, 59], ⟨129, true, (193523/1000000)⟩⟩, ⟨.polynomial 29, [15, 55, 25, 12, 61, 86, 73], ⟨178, true, (29249/250000)⟩⟩, ⟨.polynomial 85, [39, 100, 24, 18, 105, 86, 81], ⟨168, true, (23001/200000)⟩⟩, ⟨.polynomial 105, [31, 55, 35, 87, 36, 0, 61], ⟨689, true, (116719/500000)⟩⟩, ⟨.polynomial 114, [26, 84, 89, 43, 54, 12, 71], ⟨47, true, (7581/50000)⟩⟩, ⟨.polynomial 31, [69, 85, 101, 14, 23, 97, 68], ⟨479, true, (95633/500000)⟩⟩, ⟨.polynomial 33, [27, 24, 102], ⟨24, true, (471733/1000000)⟩⟩, ⟨.polynomial 35, [85, 105, 23], ⟨26, false, (176657/500000)⟩⟩]
def state89 : List Endpoint := [⟨26, false, (176657/500000)⟩, ⟨24, true, (471733/1000000)⟩, ⟨479, true, (95633/500000)⟩, ⟨47, true, (7581/50000)⟩, ⟨689, true, (116719/500000)⟩, ⟨168, true, (23001/200000)⟩, ⟨178, true, (29249/250000)⟩, ⟨129, true, (193523/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 35, [29, 106, 24], ⟨28, true, (219127/500000)⟩⟩, ⟨.polynomial 35, [30, 87, 107], ⟨268, false, (66649/250000)⟩⟩, ⟨.polynomial 36, [30, 28, 10], ⟨34, true, (439083/1000000)⟩⟩, ⟨.polynomial 68, [16, 20, 99], ⟨39, true, (109161/250000)⟩⟩, ⟨.polynomial 69, [7, 112, 56], ⟨45, true, (416307/1000000)⟩⟩, ⟨.polynomial 37, [8, 22, 7], ⟨49, true, (57499/125000)⟩⟩, ⟨.polynomial 106, [114, 61, 16], ⟨56, true, (188119/500000)⟩⟩, ⟨.polynomial 38, [19, 107, 103], ⟨239, true, (41749/100000)⟩⟩]
def state90 : List Endpoint := [⟨239, true, (41749/100000)⟩, ⟨56, true, (188119/500000)⟩, ⟨49, true, (57499/125000)⟩, ⟨45, true, (416307/1000000)⟩, ⟨39, true, (109161/250000)⟩, ⟨34, true, (439083/1000000)⟩, ⟨268, false, (66649/250000)⟩, ⟨28, true, (219127/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 71, [112, 33, 72], ⟨124, true, (138861/250000)⟩⟩, ⟨.polynomial 40, [113, 20, 72], ⟨247, true, (87997/200000)⟩⟩, ⟨.polynomial 107, [114, 79, 26], ⟨249, true, (186169/250000)⟩⟩, ⟨.polynomial 118, [91, 111, 13], ⟨247, false, (592229/1000000)⟩⟩, ⟨.polynomial 41, [115, 36, 39], ⟨258, true, (12907/31250)⟩⟩, ⟨.polynomial 43, [24, 113, 101], ⟨269, true, (365923/1000000)⟩⟩, ⟨.polynomial 113, [38, 0, 18], ⟨289, true, (728629/1000000)⟩⟩, ⟨.polynomial 95, [23, 30, 79], ⟨134, true, (482759/1000000)⟩⟩]
def state91 : List Endpoint := [⟨134, true, (482759/1000000)⟩, ⟨289, true, (728629/1000000)⟩, ⟨269, true, (365923/1000000)⟩, ⟨258, true, (12907/31250)⟩, ⟨247, false, (592229/1000000)⟩, ⟨249, true, (186169/250000)⟩, ⟨247, true, (87997/200000)⟩, ⟨124, true, (138861/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨134, true, (482759/1000000)⟩, ⟨289, true, (728629/1000000)⟩, ⟨269, true, (365923/1000000)⟩, ⟨258, true, (12907/31250)⟩, ⟨247, false, (592229/1000000)⟩, ⟨249, true, (186169/250000)⟩, ⟨247, true, (87997/200000)⟩, ⟨124, true, (138861/250000)⟩, ⟨239, true, (41749/100000)⟩, ⟨56, true, (188119/500000)⟩, ⟨49, true, (57499/125000)⟩, ⟨45, true, (416307/1000000)⟩, ⟨39, true, (109161/250000)⟩, ⟨34, true, (439083/1000000)⟩, ⟨268, false, (66649/250000)⟩, ⟨28, true, (219127/500000)⟩, ⟨26, false, (176657/500000)⟩, ⟨24, true, (471733/1000000)⟩, ⟨479, true, (95633/500000)⟩, ⟨47, true, (7581/50000)⟩, ⟨689, true, (116719/500000)⟩, ⟨168, true, (23001/200000)⟩, ⟨178, true, (29249/250000)⟩, ⟨129, true, (193523/1000000)⟩, ⟨346, true, (122307/1000000)⟩, ⟨29, true, (45653/250000)⟩, ⟨267, true, (179923/1000000)⟩, ⟨237, true, (23149/100000)⟩, ⟨357, true, (18697/100000)⟩, ⟨136, true, (38087/250000)⟩, ⟨79, true, (58553/500000)⟩, ⟨137, true, (183169/1000000)⟩, ⟨127, true, (185151/1000000)⟩, ⟨589, true, (111947/1000000)⟩, ⟨248, true, (11141/100000)⟩, ⟨48, true, (18503/125000)⟩, ⟨268, true, (32317/250000)⟩, ⟨126, true, (12717/50000)⟩, ⟨46, true, (162747/1000000)⟩, ⟨568, true, (47689/250000)⟩, ⟨26, true, (107993/500000)⟩, ⟨14, true, (155441/1000000)⟩, ⟨148, true, (148327/1000000)⟩, ⟨489, true, (357/3125)⟩, ⟨18, true, (18337/125000)⟩, ⟨145, true, (357687/1000000)⟩, ⟨378, true, (10787/31250)⟩, ⟨245, true, (49583/125000)⟩, ⟨58, true, (11727/25000)⟩, ⟨25, true, (78839/200000)⟩, ⟨478, true, (53179/500000)⟩, ⟨457, true, (171687/1000000)⟩, ⟨678, true, (120357/1000000)⟩, ⟨347, false, (64137/125000)⟩, ⟨467, false, (30953/125000)⟩, ⟨17, true, (9919/100000)⟩, ⟨67, false, (87811/250000)⟩, ⟨179, true, (8497/62500)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 53, 55, 62, 64, 66, 67, 68, 69, 70, 73, 74, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 96, [28, 31, 74], ⟨135, true, (463139/1000000)⟩⟩, ⟨.polynomial 97, [77, 19, 58], ⟨149, true, (210109/500000)⟩⟩, ⟨.polynomial 87, [56, 58], ⟨47, false, (377101/1000000)⟩⟩, ⟨.polynomial 98, [48], ⟨134, false, (642313/1000000)⟩⟩, ⟨.polynomial 98, [4], ⟨145, false, (517241/1000000)⟩⟩, ⟨.polynomial 99, [4], ⟨345, false, (536861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 42, 95, 46, 17, 53, 84], ⟨456, true, (8587/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 43, 96, 47, 48, 14, 49], ⟨146, true, (26963/125000)⟩⟩]
def state92 : List Endpoint := [⟨146, true, (26963/125000)⟩, ⟨456, true, (8587/40000)⟩, ⟨345, false, (536861/1000000)⟩, ⟨145, false, (517241/1000000)⟩, ⟨134, false, (642313/1000000)⟩, ⟨47, false, (377101/1000000)⟩, ⟨149, true, (210109/500000)⟩, ⟨135, true, (463139/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 44, 97, 48, 27, 14, 58], ⟨467, true, (170429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [78, 45, 98, 49, 19, 14, 52], ⟨469, true, (146877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 46, 99, 50, 65, 42, 32], ⟨167, true, (1497/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [78, 62, 102, 30, 101, 9, 84], ⟨179, true, (137103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [16, 3, 38, 99, 100, 94, 58], ⟨368, true, (132601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [17, 4, 39, 100, 97, 90, 85], ⟨569, true, (73263/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [77, 4, 16, 101, 31, 39], ⟨26, true, (216317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [78, 5, 17, 102, 109, 56, 105], ⟨16, true, (29767/250000)⟩⟩]
def state93 : List Endpoint := [⟨16, true, (29767/250000)⟩, ⟨26, true, (216317/1000000)⟩, ⟨569, true, (73263/500000)⟩, ⟨368, true, (132601/1000000)⟩, ⟨179, true, (137103/1000000)⟩, ⟨167, true, (1497/12500)⟩, ⟨469, true, (146877/500000)⟩, ⟨467, true, (170429/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [79, 6, 18, 103, 79], ⟨269, false, (489741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [80, 7, 19, 104, 80], ⟨469, false, (104393/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [81, 8, 20, 105, 79, 61], ⟨689, false, (184939/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [82, 37, 102, 25, 113, 60, 109], ⟨17, true, (797/8000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 91, 103, 46, 36, 88], ⟨27, false, (212037/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [4, 92, 104, 47, 36, 110, 86], ⟨78, false, (17709/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [5, 93, 105, 48, 36, 83], ⟨278, false, (297117/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 94, 106, 49, 70, 16, 100], ⟨457, true, (17377/100000)⟩⟩]
def state94 : List Endpoint := [⟨457, true, (17377/100000)⟩, ⟨278, false, (297117/500000)⟩, ⟨78, false, (17709/40000)⟩, ⟨27, false, (212037/500000)⟩, ⟨17, true, (797/8000)⟩, ⟨689, false, (184939/500000)⟩, ⟨469, false, (104393/250000)⟩, ⟨269, false, (489741/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [7, 95, 107, 50, 111, 6], ⟨467, false, (241321/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [8, 96, 108, 51, 30, 15], ⟨479, true, (98597/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [9, 97, 109, 52, 29, 65, 59], ⟨578, true, (36817/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 98, 110, 53, 28, 47], ⟨789, true, (45673/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,7, false⟩, [5, 80, 64, 54, 7, 6], ⟨67, false, (342639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [82, 20, 110, 53, 25, 105], ⟨146, false, (43827/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [25, 104, 106, 6, 47, 79, 124], ⟨27, true, (215251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 105, 107, 7, 69, 40, 15], ⟨67, true, (4329/25000)⟩⟩]
def state95 : List Endpoint := [⟨67, true, (4329/25000)⟩, ⟨27, true, (215251/1000000)⟩, ⟨146, false, (43827/125000)⟩, ⟨67, false, (342639/1000000)⟩, ⟨789, true, (45673/250000)⟩, ⟨578, true, (36817/200000)⟩, ⟨479, true, (98597/500000)⟩, ⟨467, false, (241321/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨67, true, (4329/25000)⟩, ⟨27, true, (215251/1000000)⟩, ⟨146, false, (43827/125000)⟩, ⟨67, false, (342639/1000000)⟩, ⟨789, true, (45673/250000)⟩, ⟨578, true, (36817/200000)⟩, ⟨479, true, (98597/500000)⟩, ⟨467, false, (241321/1000000)⟩, ⟨457, true, (17377/100000)⟩, ⟨17, true, (797/8000)⟩, ⟨689, false, (184939/500000)⟩, ⟨469, false, (104393/250000)⟩, ⟨269, false, (489741/1000000)⟩, ⟨26, true, (216317/1000000)⟩, ⟨569, true, (73263/500000)⟩, ⟨368, true, (132601/1000000)⟩, ⟨179, true, (137103/1000000)⟩, ⟨167, true, (1497/12500)⟩, ⟨469, true, (146877/500000)⟩, ⟨467, true, (170429/1000000)⟩, ⟨146, true, (26963/125000)⟩, ⟨456, true, (8587/40000)⟩, ⟨345, false, (536861/1000000)⟩, ⟨145, false, (517241/1000000)⟩, ⟨134, false, (642313/1000000)⟩, ⟨47, false, (377101/1000000)⟩, ⟨289, true, (728629/1000000)⟩, ⟨269, true, (365923/1000000)⟩, ⟨239, true, (41749/100000)⟩, ⟨39, true, (109161/250000)⟩, ⟨34, true, (439083/1000000)⟩, ⟨26, false, (176657/500000)⟩, ⟨689, true, (116719/500000)⟩, ⟨168, true, (23001/200000)⟩, ⟨129, true, (193523/1000000)⟩, ⟨346, true, (122307/1000000)⟩, ⟨267, true, (179923/1000000)⟩, ⟨237, true, (23149/100000)⟩, ⟨357, true, (18697/100000)⟩, ⟨136, true, (38087/250000)⟩, ⟨79, true, (58553/500000)⟩, ⟨137, true, (183169/1000000)⟩, ⟨248, true, (11141/100000)⟩, ⟨48, true, (18503/125000)⟩, ⟨268, true, (32317/250000)⟩, ⟨126, true, (12717/50000)⟩, ⟨46, true, (162747/1000000)⟩, ⟨14, true, (155441/1000000)⟩, ⟨148, true, (148327/1000000)⟩, ⟨489, true, (357/3125)⟩, ⟨18, true, (18337/125000)⟩, ⟨58, true, (11727/25000)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 40, 44, 45, 48, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 73, 74, 75, 76, 80, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [23, 67, 69, 8, 43, 51, 50], ⟨78, true, (204899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 68, 70, 9, 23, 25], ⟨347, false, (101573/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 18, 8, 71, 32, 88, 31], ⟨37, true, (230961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [56, 19, 9, 72, 71, 36, 35], ⟨678, true, (12323/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [56, 68, 20, 21, 52, 72, 53], ⟨478, true, (13493/125000)⟩⟩, ⟨.polynomial 47, [18, 51, 85], ⟨24, true, (7376/15625)⟩⟩, ⟨.polynomial 48, [7, 90, 84], ⟨25, true, (401251/1000000)⟩⟩, ⟨.polynomial 49, [20, 89, 51], ⟨28, true, (87717/200000)⟩⟩]
def state96 : List Endpoint := [⟨28, true, (87717/200000)⟩, ⟨25, true, (401251/1000000)⟩, ⟨24, true, (7376/15625)⟩, ⟨478, true, (13493/125000)⟩, ⟨678, true, (12323/100000)⟩, ⟨37, true, (230961/1000000)⟩, ⟨347, false, (101573/200000)⟩, ⟨78, true, (204899/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 73, [5, 92, 46], ⟨35, true, (510931/1000000)⟩⟩, ⟨.polynomial 75, [93, 8, 14], ⟨58, true, (7531/15625)⟩⟩, ⟨.polynomial 52, [10, 50, 74], ⟨69, true, (191633/500000)⟩⟩, ⟨.polynomial 53, [10, 51, 15], ⟨89, true, (504697/1000000)⟩⟩, ⟨.polynomial 54, [92, 91, 33], ⟨245, true, (16027/40000)⟩⟩, ⟨.polynomial 76, [93, 58, 33], ⟨124, true, (140761/250000)⟩⟩, ⟨.polynomial 55, [94, 50, 33], ⟨247, true, (55419/125000)⟩⟩, ⟨.polynomial 88, [95, 42, 33], ⟨249, true, (752677/1000000)⟩⟩]
def state97 : List Endpoint := [⟨249, true, (752677/1000000)⟩, ⟨247, true, (55419/125000)⟩, ⟨124, true, (140761/250000)⟩, ⟨245, true, (16027/40000)⟩, ⟨89, true, (504697/1000000)⟩, ⟨69, true, (191633/500000)⟩, ⟨58, true, (7531/15625)⟩, ⟨35, true, (510931/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 89, [51, 55, 36], ⟨134, true, (490359/1000000)⟩⟩, ⟨.polynomial 57, [52, 91, 36], ⟨347, true, (48217/125000)⟩⟩, ⟨.polynomial 58, [53, 91, 36], ⟨349, true, (509061/1000000)⟩⟩, ⟨.polynomial 78, [60, 91, 35], ⟨139, true, (51659/125000)⟩⟩, ⟨.polynomial 59, [94, 35, 16], ⟨378, true, (348831/1000000)⟩⟩, ⟨.polynomial 0, [36, 94, 53], ⟨389, true, (459039/1000000)⟩⟩, ⟨.polynomial 60, [30, 91, 89], ⟨145, true, (35977/100000)⟩⟩, ⟨.polynomial 1, [92, 29, 39], ⟨149, true, (427297/1000000)⟩⟩]
def state98 : List Endpoint := [⟨149, true, (427297/1000000)⟩, ⟨145, true, (35977/100000)⟩, ⟨389, true, (459039/1000000)⟩, ⟨378, true, (348831/1000000)⟩, ⟨139, true, (51659/125000)⟩, ⟨349, true, (509061/1000000)⟩, ⟨347, true, (48217/125000)⟩, ⟨134, true, (490359/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 79, [41, 40, 88], ⟨169, true, (349863/1000000)⟩⟩, ⟨.polynomial 115, [112, 13, 17, 108, 86], ⟨18, true, (152411/1000000)⟩⟩, ⟨.polynomial 61, [107, 10, 54, 68, 81], ⟨234, true, (132929/1000000)⟩⟩, ⟨.polynomial 116, [57, 96, 74, 9, 51], ⟨47, true, (156923/1000000)⟩⟩, ⟨.polynomial 119, [1, 76, 14, 103, 52], ⟨248, true, (112219/1000000)⟩⟩, ⟨.polynomial 5, [0, 99, 13, 100, 87], ⟨489, true, (29143/250000)⟩⟩, ⟨.polynomial 90, [50, 0, 6, 98, 41], ⟨148, true, (155383/1000000)⟩⟩, ⟨.polynomial 7, [118, 7, 114, 17, 87], ⟨14, true, (80007/500000)⟩⟩]
def state99 : List Endpoint := [⟨14, true, (80007/500000)⟩, ⟨148, true, (155383/1000000)⟩, ⟨489, true, (29143/250000)⟩, ⟨248, true, (112219/1000000)⟩, ⟨47, true, (156923/1000000)⟩, ⟨234, true, (132929/1000000)⟩, ⟨18, true, (152411/1000000)⟩, ⟨169, true, (349863/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 102, [78, 59, 21, 112, 43], ⟨26, true, (28497/125000)⟩⟩, ⟨.polynomial 8, [115, 60, 22, 77, 64], ⟨689, true, (47309/200000)⟩⟩, ⟨.polynomial 91, [116, 107, 23, 49, 44], ⟨36, true, (160783/1000000)⟩⟩, ⟨.polynomial 92, [117, 53, 24, 103, 45], ⟨46, true, (85113/500000)⟩⟩, ⟨.polynomial 93, [116, 11, 63, 56, 47], ⟨126, true, (266943/1000000)⟩⟩, ⟨.polynomial 104, [117, 3, 64, 105, 48], ⟨268, true, (134179/1000000)⟩⟩, ⟨.polynomial 110, [120, 8, 26, 106, 48], ⟨48, true, (9763/62500)⟩⟩, ⟨.polynomial 10, [120, 9, 65, 114, 93], ⟨248, true, (56959/500000)⟩⟩]
def state100 : List Endpoint := [⟨248, true, (56959/500000)⟩, ⟨48, true, (9763/62500)⟩, ⟨268, true, (134179/1000000)⟩, ⟨126, true, (266943/1000000)⟩, ⟨46, true, (85113/500000)⟩, ⟨36, true, (160783/1000000)⟩, ⟨689, true, (47309/200000)⟩, ⟨26, true, (28497/125000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨248, true, (56959/500000)⟩, ⟨48, true, (9763/62500)⟩, ⟨268, true, (134179/1000000)⟩, ⟨126, true, (266943/1000000)⟩, ⟨46, true, (85113/500000)⟩, ⟨36, true, (160783/1000000)⟩, ⟨26, true, (28497/125000)⟩, ⟨14, true, (80007/500000)⟩, ⟨148, true, (155383/1000000)⟩, ⟨489, true, (29143/250000)⟩, ⟨47, true, (156923/1000000)⟩, ⟨234, true, (132929/1000000)⟩, ⟨18, true, (152411/1000000)⟩, ⟨169, true, (349863/1000000)⟩, ⟨149, true, (427297/1000000)⟩, ⟨145, true, (35977/100000)⟩, ⟨389, true, (459039/1000000)⟩, ⟨378, true, (348831/1000000)⟩, ⟨139, true, (51659/125000)⟩, ⟨349, true, (509061/1000000)⟩, ⟨347, true, (48217/125000)⟩, ⟨134, true, (490359/1000000)⟩, ⟨249, true, (752677/1000000)⟩, ⟨247, true, (55419/125000)⟩, ⟨124, true, (140761/250000)⟩, ⟨245, true, (16027/40000)⟩, ⟨89, true, (504697/1000000)⟩, ⟨58, true, (7531/15625)⟩, ⟨35, true, (510931/1000000)⟩, ⟨25, true, (401251/1000000)⟩, ⟨24, true, (7376/15625)⟩, ⟨478, true, (13493/125000)⟩, ⟨347, false, (101573/200000)⟩, ⟨67, true, (4329/25000)⟩, ⟨146, false, (43827/125000)⟩, ⟨67, false, (342639/1000000)⟩, ⟨467, false, (241321/1000000)⟩, ⟨457, true, (17377/100000)⟩, ⟨17, true, (797/8000)⟩, ⟨269, false, (489741/1000000)⟩, ⟨569, true, (73263/500000)⟩, ⟨368, true, (132601/1000000)⟩, ⟨179, true, (137103/1000000)⟩, ⟨469, true, (146877/500000)⟩, ⟨467, true, (170429/1000000)⟩, ⟨146, true, (26963/125000)⟩, ⟨145, false, (517241/1000000)⟩, ⟨134, false, (642313/1000000)⟩, ⟨47, false, (377101/1000000)⟩, ⟨289, true, (728629/1000000)⟩, ⟨269, true, (365923/1000000)⟩, ⟨239, true, (41749/100000)⟩, ⟨26, false, (176657/500000)⟩, ⟨129, true, (193523/1000000)⟩, ⟨237, true, (23149/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 38, 40, 42, 43, 47, 48, 49, 52, 54, 55, 56, 58, 59, 60, 63, 64, 65, 66, 67, 68, 71, 74, 77, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 94, [22, 66, 78, 43, 39], ⟨479, true, (198713/1000000)⟩⟩, ⟨.polynomial 14, [25, 87, 72, 30, 24, 88, 63], ⟨127, true, (94863/500000)⟩⟩, ⟨.polynomial 15, [23, 88, 73, 30, 22, 89, 64], ⟨137, true, (93473/500000)⟩⟩, ⟨.polynomial 117, [71, 13, 17, 89, 75, 41, 49], ⟨79, true, (24591/200000)⟩⟩, ⟨.polynomial 17, [86, 30, 54, 5, 26, 88, 68], ⟨469, true, (302469/1000000)⟩⟩, ⟨.polynomial 83, [18, 16, 80, 29, 23, 87, 64], ⟨136, true, (156651/1000000)⟩⟩, ⟨.polynomial 84, [31, 80, 78, 60, 85, 26, 65], ⟨357, true, (9493/50000)⟩⟩, ⟨.polynomial 25, [35, 78, 0, 14, 93, 28, 53], ⟨37, true, (238767/1000000)⟩⟩]
def state101 : List Endpoint := [⟨37, true, (238767/1000000)⟩, ⟨357, true, (9493/50000)⟩, ⟨136, true, (156651/1000000)⟩, ⟨469, true, (302469/1000000)⟩, ⟨79, true, (24591/200000)⟩, ⟨137, true, (93473/500000)⟩, ⟨127, true, (94863/500000)⟩, ⟨479, true, (198713/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 26, [82, 32, 86, 29, 59, 79, 64], ⟨237, true, (11883/50000)⟩⟩, ⟨.polynomial 27, [75, 33, 87, 54, 59, 80, 65], ⟨267, true, (3699/20000)⟩⟩, ⟨.polynomial 65, [76, 25, 77, 55, 50, 81, 66], ⟨567, true, (116657/1000000)⟩⟩, ⟨.polynomial 111, [100, 6, 64, 15, 96, 93, 45], ⟨29, true, (198853/1000000)⟩⟩, ⟨.polynomial 66, [95, 7, 28, 94, 63, 82, 69], ⟨346, true, (125097/1000000)⟩⟩, ⟨.polynomial 112, [102, 12, 98, 36, 1, 84, 61], ⟨129, true, (41477/200000)⟩⟩, ⟨.polynomial 29, [14, 56, 23, 12, 63, 85, 73], ⟨178, true, (120363/1000000)⟩⟩, ⟨.polynomial 85, [39, 99, 22, 17, 104, 85, 80], ⟨168, true, (5977/50000)⟩⟩]
def state102 : List Endpoint := [⟨168, true, (5977/50000)⟩, ⟨178, true, (120363/1000000)⟩, ⟨129, true, (41477/200000)⟩, ⟨346, true, (125097/1000000)⟩, ⟨29, true, (198853/1000000)⟩, ⟨567, true, (116657/1000000)⟩, ⟨267, true, (3699/20000)⟩, ⟨237, true, (11883/50000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 105, [30, 57, 34, 86, 35, 0, 63], ⟨689, true, (24279/100000)⟩⟩, ⟨.polynomial 31, [47, 83, 99, 13, 21, 95, 69], ⟨479, true, (201429/1000000)⟩⟩, ⟨.polynomial 33, [24, 22, 100], ⟨24, true, (245601/500000)⟩⟩, ⟨.polynomial 35, [83, 103, 21], ⟨26, false, (348403/1000000)⟩⟩, ⟨.polynomial 36, [25, 24, 7], ⟨34, true, (228053/500000)⟩⟩, ⟨.polynomial 120, [13, 107, 14], ⟨35, true, (521627/1000000)⟩⟩, ⟨.polynomial 69, [32, 108, 59], ⟨45, true, (423693/1000000)⟩⟩, ⟨.polynomial 37, [33, 19, 5], ⟨49, true, (481307/1000000)⟩⟩]
def state103 : List Endpoint := [⟨49, true, (481307/1000000)⟩, ⟨45, true, (423693/1000000)⟩, ⟨35, true, (521627/1000000)⟩, ⟨34, true, (228053/500000)⟩, ⟨26, false, (348403/1000000)⟩, ⟨24, true, (245601/500000)⟩, ⟨479, true, (201429/1000000)⟩, ⟨689, true, (24279/100000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 106, [110, 57, 13], ⟨56, true, (382817/1000000)⟩⟩, ⟨.polynomial 38, [16, 103, 99], ⟨239, true, (21183/50000)⟩⟩, ⟨.polynomial 71, [108, 29, 71], ⟨124, true, (575647/1000000)⟩⟩, ⟨.polynomial 40, [109, 17, 71], ⟨247, true, (448379/1000000)⟩⟩, ⟨.polynomial 107, [110, 78, 23], ⟨249, true, (47587/62500)⟩⟩, ⟨.polynomial 118, [88, 107, 11], ⟨247, false, (291033/500000)⟩⟩, ⟨.polynomial 108, [33, 32, 14], ⟨128, true, (260331/500000)⟩⟩, ⟨.polynomial 43, [21, 109, 97], ⟨269, true, (7419/20000)⟩⟩]
def state104 : List Endpoint := [⟨269, true, (7419/20000)⟩, ⟨128, true, (260331/500000)⟩, ⟨247, false, (291033/500000)⟩, ⟨249, true, (47587/62500)⟩, ⟨247, true, (448379/1000000)⟩, ⟨124, true, (575647/1000000)⟩, ⟨239, true, (21183/50000)⟩, ⟨56, true, (382817/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨269, true, (7419/20000)⟩, ⟨128, true, (260331/500000)⟩, ⟨247, false, (291033/500000)⟩, ⟨249, true, (47587/62500)⟩, ⟨247, true, (448379/1000000)⟩, ⟨124, true, (575647/1000000)⟩, ⟨239, true, (21183/50000)⟩, ⟨56, true, (382817/1000000)⟩, ⟨49, true, (481307/1000000)⟩, ⟨45, true, (423693/1000000)⟩, ⟨35, true, (521627/1000000)⟩, ⟨34, true, (228053/500000)⟩, ⟨26, false, (348403/1000000)⟩, ⟨24, true, (245601/500000)⟩, ⟨479, true, (201429/1000000)⟩, ⟨689, true, (24279/100000)⟩, ⟨178, true, (120363/1000000)⟩, ⟨129, true, (41477/200000)⟩, ⟨346, true, (125097/1000000)⟩, ⟨29, true, (198853/1000000)⟩, ⟨267, true, (3699/20000)⟩, ⟨357, true, (9493/50000)⟩, ⟨136, true, (156651/1000000)⟩, ⟨79, true, (24591/200000)⟩, ⟨137, true, (93473/500000)⟩, ⟨127, true, (94863/500000)⟩, ⟨248, true, (56959/500000)⟩, ⟨48, true, (9763/62500)⟩, ⟨268, true, (134179/1000000)⟩, ⟨126, true, (266943/1000000)⟩, ⟨46, true, (85113/500000)⟩, ⟨26, true, (28497/125000)⟩, ⟨14, true, (80007/500000)⟩, ⟨148, true, (155383/1000000)⟩, ⟨489, true, (29143/250000)⟩, ⟨47, true, (156923/1000000)⟩, ⟨18, true, (152411/1000000)⟩, ⟨145, true, (35977/100000)⟩, ⟨378, true, (348831/1000000)⟩, ⟨245, true, (16027/40000)⟩, ⟨58, true, (7531/15625)⟩, ⟨25, true, (401251/1000000)⟩, ⟨478, true, (13493/125000)⟩, ⟨347, false, (101573/200000)⟩, ⟨67, false, (342639/1000000)⟩, ⟨467, false, (241321/1000000)⟩, ⟨457, true, (17377/100000)⟩, ⟨17, true, (797/8000)⟩, ⟨179, true, (137103/1000000)⟩, ⟨146, true, (26963/125000)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 47, 49, 57, 59, 61, 63, 64, 67, 68, 69, 70, 74, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 113, [28, 0, 15], ⟨289, true, (747919/1000000)⟩⟩, ⟨.polynomial 95, [19, 23, 50], ⟨134, true, (124363/250000)⟩⟩, ⟨.polynomial 121, [26, 71, 50], ⟨139, true, (417049/1000000)⟩⟩, ⟨.polynomial 97, [69, 17, 51], ⟨149, true, (107883/250000)⟩⟩, ⟨.polynomial 87, [49, 48], ⟨47, false, (181427/500000)⟩⟩, ⟨.polynomial 98, [42], ⟨134, false, (64023/100000)⟩⟩, ⟨.polynomial 98, [4], ⟨145, false, (125637/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 35, 86, 38, 16, 46, 75], ⟨456, true, (219803/1000000)⟩⟩]
def state105 : List Endpoint := [⟨456, true, (219803/1000000)⟩, ⟨145, false, (125637/250000)⟩, ⟨134, false, (64023/100000)⟩, ⟨47, false, (181427/500000)⟩, ⟨149, true, (107883/250000)⟩, ⟨139, true, (417049/1000000)⟩, ⟨134, true, (124363/250000)⟩, ⟨289, true, (747919/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 36, 87, 39, 40, 13, 41], ⟨146, true, (112183/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 37, 88, 40, 44, 13, 51], ⟨467, true, (174367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [69, 38, 89, 41, 18, 13, 44], ⟨469, true, (61157/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [70, 39, 90, 42, 58, 36, 27], ⟨167, true, (122397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [71, 40, 91, 43, 48, 13], ⟨168, true, (14957/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 59, 94, 48, 93, 9, 76], ⟨179, true, (34657/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [16, 4, 34, 91, 92, 86, 52], ⟨368, true, (1071/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [69, 4, 15, 92, 28, 34], ⟨26, true, (45797/200000)⟩⟩]
def state106 : List Endpoint := [⟨26, true, (45797/200000)⟩, ⟨368, true, (1071/8000)⟩, ⟨179, true, (34657/250000)⟩, ⟨168, true, (14957/125000)⟩, ⟨167, true, (122397/1000000)⟩, ⟨469, true, (61157/200000)⟩, ⟨467, true, (174367/1000000)⟩, ⟨146, true, (112183/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 5, 16, 93, 100, 48, 96], ⟨16, true, (121361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [71, 6, 17, 94, 71], ⟨269, false, (47771/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [72, 7, 18, 95, 72], ⟨469, false, (82509/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [73, 8, 19, 96, 71, 53], ⟨689, false, (363209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [74, 34, 93, 24, 104, 52, 100], ⟨17, true, (10011/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [3, 82, 94, 41, 60, 13, 88], ⟨457, true, (177583/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [4, 83, 95, 42, 25, 11], ⟨479, true, (51939/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 6,8, true⟩, [5, 84, 96, 43, 51, 3], ⟨678, false, (19567/100000)⟩⟩]
def state107 : List Endpoint := [⟨678, false, (19567/100000)⟩, ⟨479, true, (51939/250000)⟩, ⟨457, true, (177583/1000000)⟩, ⟨17, true, (10011/100000)⟩, ⟨689, false, (363209/1000000)⟩, ⟨469, false, (82509/200000)⟩, ⟨269, false, (47771/100000)⟩, ⟨16, true, (121361/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 85, 97, 44, 23, 39], ⟨789, true, (19287/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [68, 15, 96, 43, 19, 91], ⟨146, false, (342383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [19, 90, 92, 4, 39, 67, 110], ⟨27, true, (111867/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 91, 93, 5, 38, 37, 110], ⟨37, true, (47903/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 92, 94, 6, 58, 35, 11], ⟨67, true, (44697/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 93, 95, 7, 56, 69, 65], ⟨78, true, (214103/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [81, 16, 7, 96, 28, 27], ⟨137, true, (37439/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [82, 17, 8, 97, 96, 18, 46], ⟨678, true, (126823/1000000)⟩⟩]
def state108 : List Endpoint := [⟨678, true, (126823/1000000)⟩, ⟨137, true, (37439/200000)⟩, ⟨78, true, (214103/1000000)⟩, ⟨67, true, (44697/250000)⟩, ⟨37, true, (47903/200000)⟩, ⟨27, true, (111867/500000)⟩, ⟨146, false, (342383/1000000)⟩, ⟨789, true, (19287/100000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨678, true, (126823/1000000)⟩, ⟨137, true, (37439/200000)⟩, ⟨78, true, (214103/1000000)⟩, ⟨67, true, (44697/250000)⟩, ⟨37, true, (47903/200000)⟩, ⟨27, true, (111867/500000)⟩, ⟨146, false, (342383/1000000)⟩, ⟨789, true, (19287/100000)⟩, ⟨678, false, (19567/100000)⟩, ⟨479, true, (51939/250000)⟩, ⟨457, true, (177583/1000000)⟩, ⟨17, true, (10011/100000)⟩, ⟨689, false, (363209/1000000)⟩, ⟨469, false, (82509/200000)⟩, ⟨269, false, (47771/100000)⟩, ⟨26, true, (45797/200000)⟩, ⟨368, true, (1071/8000)⟩, ⟨179, true, (34657/250000)⟩, ⟨167, true, (122397/1000000)⟩, ⟨469, true, (61157/200000)⟩, ⟨467, true, (174367/1000000)⟩, ⟨146, true, (112183/500000)⟩, ⟨456, true, (219803/1000000)⟩, ⟨145, false, (125637/250000)⟩, ⟨134, false, (64023/100000)⟩, ⟨47, false, (181427/500000)⟩, ⟨289, true, (747919/1000000)⟩, ⟨269, true, (7419/20000)⟩, ⟨239, true, (21183/50000)⟩, ⟨34, true, (228053/500000)⟩, ⟨26, false, (348403/1000000)⟩, ⟨689, true, (24279/100000)⟩, ⟨129, true, (41477/200000)⟩, ⟨346, true, (125097/1000000)⟩, ⟨267, true, (3699/20000)⟩, ⟨357, true, (9493/50000)⟩, ⟨136, true, (156651/1000000)⟩, ⟨79, true, (24591/200000)⟩, ⟨248, true, (56959/500000)⟩, ⟨268, true, (134179/1000000)⟩, ⟨126, true, (266943/1000000)⟩, ⟨46, true, (85113/500000)⟩, ⟨14, true, (80007/500000)⟩, ⟨148, true, (155383/1000000)⟩, ⟨489, true, (29143/250000)⟩, ⟨169, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 38, 43, 44, 47, 49, 50, 52, 53, 54, 55, 58, 60, 61, 62, 64, 65, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [45, 56, 17, 18, 43, 60, 44], ⟨478, true, (109883/1000000)⟩⟩, ⟨.polynomial 47, [16, 42, 73], ⟨24, true, (492211/1000000)⟩⟩, ⟨.polynomial 48, [7, 78, 72], ⟨25, true, (204867/500000)⟩⟩, ⟨.polynomial 49, [18, 77, 42], ⟨28, true, (114041/250000)⟩⟩, ⟨.polynomial 73, [8, 80, 39], ⟨35, true, (4179/8000)⟩⟩, ⟨.polynomial 52, [8, 42, 61], ⟨69, true, (394743/1000000)⟩⟩, ⟨.polynomial 53, [8, 43, 13], ⟨89, true, (66241/125000)⟩⟩, ⟨.polynomial 54, [79, 78, 29], ⟨245, true, (405803/1000000)⟩⟩]
def state109 : List Endpoint := [⟨245, true, (405803/1000000)⟩, ⟨89, true, (66241/125000)⟩, ⟨69, true, (394743/1000000)⟩, ⟨35, true, (4179/8000)⟩, ⟨28, true, (114041/250000)⟩, ⟨25, true, (204867/500000)⟩, ⟨24, true, (492211/1000000)⟩, ⟨478, true, (109883/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 76, [80, 48, 29], ⟨124, true, (584309/1000000)⟩⟩, ⟨.polynomial 55, [81, 43, 29], ⟨247, true, (452317/1000000)⟩⟩, ⟨.polynomial 88, [82, 37, 29], ⟨249, true, (153947/200000)⟩⟩, ⟨.polynomial 89, [44, 47, 32], ⟨134, true, (253057/500000)⟩⟩, ⟨.polynomial 57, [45, 78, 32], ⟨347, true, (24529/62500)⟩⟩, ⟨.polynomial 58, [46, 78, 32], ⟨349, true, (261941/500000)⟩⟩, ⟨.polynomial 78, [15, 78, 31], ⟨139, true, (418823/1000000)⟩⟩, ⟨.polynomial 59, [81, 31, 15], ⟨378, true, (176849/500000)⟩⟩]
def state110 : List Endpoint := [⟨378, true, (176849/500000)⟩, ⟨139, true, (418823/1000000)⟩, ⟨349, true, (261941/500000)⟩, ⟨347, true, (24529/62500)⟩, ⟨134, true, (253057/500000)⟩, ⟨249, true, (153947/200000)⟩, ⟨247, true, (452317/1000000)⟩, ⟨124, true, (584309/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 0, [32, 81, 47], ⟨389, true, (93933/200000)⟩⟩, ⟨.polynomial 60, [27, 78, 76], ⟨145, true, (363583/1000000)⟩⟩, ⟨.polynomial 1, [79, 27, 35], ⟨149, true, (54923/125000)⟩⟩, ⟨.polynomial 79, [37, 36, 75], ⟨169, true, (14161/40000)⟩⟩, ⟨.polynomial 115, [98, 13, 16, 95, 73], ⟨18, true, (4979/31250)⟩⟩, ⟨.polynomial 61, [94, 10, 49, 59, 68], ⟨234, true, (27347/200000)⟩⟩, ⟨.polynomial 116, [51, 83, 64, 9, 46], ⟨47, true, (164343/1000000)⟩⟩, ⟨.polynomial 119, [1, 66, 14, 90, 47], ⟨248, true, (59031/500000)⟩⟩]
def state111 : List Endpoint := [⟨248, true, (59031/500000)⟩, ⟨47, true, (164343/1000000)⟩, ⟨234, true, (27347/200000)⟩, ⟨18, true, (4979/31250)⟩, ⟨169, true, (14161/40000)⟩, ⟨149, true, (54923/125000)⟩, ⟨145, true, (363583/1000000)⟩, ⟨389, true, (93933/200000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 5, [0, 86, 13, 87, 74], ⟨489, true, (119659/1000000)⟩⟩, ⟨.polynomial 90, [46, 0, 6, 85, 38], ⟨148, true, (164127/1000000)⟩⟩, ⟨.polynomial 7, [104, 7, 101, 17, 74], ⟨14, true, (165403/1000000)⟩⟩, ⟨.polynomial 102, [68, 54, 21, 99, 40], ⟨26, true, (242049/1000000)⟩⟩, ⟨.polynomial 8, [102, 55, 22, 67, 58], ⟨689, true, (62761/250000)⟩⟩, ⟨.polynomial 91, [103, 94, 23, 45, 41], ⟨36, true, (16931/100000)⟩⟩, ⟨.polynomial 92, [104, 49, 24, 90, 42], ⟨46, true, (17937/100000)⟩⟩, ⟨.polynomial 93, [103, 11, 58, 52, 44], ⟨126, true, (17597/62500)⟩⟩]
def state112 : List Endpoint := [⟨126, true, (17597/62500)⟩, ⟨46, true, (17937/100000)⟩, ⟨36, true, (16931/100000)⟩, ⟨689, true, (62761/250000)⟩, ⟨26, true, (242049/1000000)⟩, ⟨14, true, (165403/1000000)⟩, ⟨148, true, (164127/1000000)⟩, ⟨489, true, (119659/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 104, [104, 3, 59, 92, 45], ⟨268, true, (17527/125000)⟩⟩, ⟨.polynomial 110, [107, 8, 26, 93, 45], ⟨48, true, (166327/1000000)⟩⟩, ⟨.polynomial 94, [23, 90, 102, 53, 48], ⟨479, true, (10469/50000)⟩⟩, ⟨.polynomial 15, [23, 111, 96, 30, 22, 112, 87], ⟨137, true, (191519/1000000)⟩⟩, ⟨.polynomial 117, [94, 13, 17, 112, 98, 47, 59], ⟨79, true, (130249/1000000)⟩⟩, ⟨.polynomial 17, [109, 30, 64, 3, 26, 111, 91], ⟨469, true, (79297/250000)⟩⟩, ⟨.polynomial 83, [18, 16, 103, 29, 23, 110, 87], ⟨136, true, (32333/200000)⟩⟩, ⟨.polynomial 122, [100, 65, 38, 71, 13, 107, 88], ⟨178, true, (122771/1000000)⟩⟩]
def state113 : List Endpoint := [⟨178, true, (122771/1000000)⟩, ⟨136, true, (32333/200000)⟩, ⟨469, true, (79297/250000)⟩, ⟨79, true, (130249/1000000)⟩, ⟨137, true, (191519/1000000)⟩, ⟨479, true, (10469/50000)⟩, ⟨48, true, (166327/1000000)⟩, ⟨268, true, (17527/125000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨178, true, (122771/1000000)⟩, ⟨136, true, (32333/200000)⟩, ⟨469, true, (79297/250000)⟩, ⟨79, true, (130249/1000000)⟩, ⟨137, true, (191519/1000000)⟩, ⟨479, true, (10469/50000)⟩, ⟨268, true, (17527/125000)⟩, ⟨126, true, (17597/62500)⟩, ⟨46, true, (17937/100000)⟩, ⟨36, true, (16931/100000)⟩, ⟨689, true, (62761/250000)⟩, ⟨26, true, (242049/1000000)⟩, ⟨14, true, (165403/1000000)⟩, ⟨148, true, (164127/1000000)⟩, ⟨489, true, (119659/1000000)⟩, ⟨248, true, (59031/500000)⟩, ⟨47, true, (164343/1000000)⟩, ⟨18, true, (4979/31250)⟩, ⟨169, true, (14161/40000)⟩, ⟨149, true, (54923/125000)⟩, ⟨145, true, (363583/1000000)⟩, ⟨389, true, (93933/200000)⟩, ⟨378, true, (176849/500000)⟩, ⟨139, true, (418823/1000000)⟩, ⟨349, true, (261941/500000)⟩, ⟨347, true, (24529/62500)⟩, ⟨134, true, (253057/500000)⟩, ⟨249, true, (153947/200000)⟩, ⟨247, true, (452317/1000000)⟩, ⟨124, true, (584309/1000000)⟩, ⟨245, true, (405803/1000000)⟩, ⟨28, true, (114041/250000)⟩, ⟨25, true, (204867/500000)⟩, ⟨24, true, (492211/1000000)⟩, ⟨478, true, (109883/1000000)⟩, ⟨78, true, (214103/1000000)⟩, ⟨146, false, (342383/1000000)⟩, ⟨678, false, (19567/100000)⟩, ⟨457, true, (177583/1000000)⟩, ⟨17, true, (10011/100000)⟩, ⟨368, true, (1071/8000)⟩, ⟨179, true, (34657/250000)⟩, ⟨167, true, (122397/1000000)⟩, ⟨467, true, (174367/1000000)⟩, ⟨146, true, (112183/500000)⟩, ⟨134, false, (64023/100000)⟩, ⟨47, false, (181427/500000)⟩, ⟨289, true, (747919/1000000)⟩, ⟨269, true, (7419/20000)⟩, ⟨239, true, (21183/50000)⟩, ⟨26, false, (348403/1000000)⟩, ⟨129, true, (41477/200000)⟩, ⟨346, true, (125097/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 42, 46, 48, 50, 51, 56, 57, 58, 60, 61, 64, 65, 66, 67, 68, 70, 72, 73, 86, 87, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 118] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 123, [37, 45, 42, 71, 0, 52, 25], ⟨168, false, (125531/500000)⟩⟩, ⟨.polynomial 26, [69, 30, 73, 27, 50, 66, 54], ⟨237, true, (122319/500000)⟩⟩, ⟨.polynomial 27, [62, 31, 74, 46, 50, 67, 55], ⟨267, true, (95299/500000)⟩⟩, ⟨.polynomial 111, [82, 5, 54, 11, 80, 77, 39], ⟨29, true, (220063/1000000)⟩⟩, ⟨.polynomial 66, [79, 6, 25, 78, 53, 68, 58], ⟨346, true, (3211/25000)⟩⟩, ⟨.polynomial 112, [84, 10, 82, 33, 1, 70, 51], ⟨129, true, (56499/250000)⟩⟩, ⟨.polynomial 124, [39, 47, 33, 45, 2, 71, 62], ⟨127, true, (12343/62500)⟩⟩, ⟨.polynomial 29, [22, 48, 21, 0, 54, 72, 62], ⟨178, true, (124991/1000000)⟩⟩]
def state114 : List Endpoint := [⟨178, true, (124991/1000000)⟩, ⟨127, true, (12343/62500)⟩, ⟨129, true, (56499/250000)⟩, ⟨346, true, (3211/25000)⟩, ⟨29, true, (220063/1000000)⟩, ⟨267, true, (95299/500000)⟩, ⟨237, true, (122319/500000)⟩, ⟨168, false, (125531/500000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 85, [37, 84, 20, 14, 87, 72, 67], ⟨168, true, (124901/1000000)⟩⟩, ⟨.polynomial 125, [88, 19, 3, 85, 86, 15, 8], ⟨29, true, (228647/1000000)⟩⟩, ⟨.polynomial 105, [29, 50, 33, 74, 34, 1, 55], ⟨689, true, (127459/500000)⟩⟩, ⟨.polynomial 31, [44, 71, 85, 14, 19, 83, 61], ⟨479, true, (107017/500000)⟩⟩, ⟨.polynomial 126, [18, 15, 88, 84, 43, 72, 62], ⟨789, true, (6219/31250)⟩⟩, ⟨.polynomial 33, [24, 21, 87], ⟨24, true, (514419/1000000)⟩⟩, ⟨.polynomial 35, [25, 90, 20], ⟨28, true, (95053/200000)⟩⟩, ⟨.polynomial 127, [24, 91, 55], ⟨38, true, (79237/200000)⟩⟩]
def state115 : List Endpoint := [⟨38, true, (79237/200000)⟩, ⟨28, true, (95053/200000)⟩, ⟨24, true, (514419/1000000)⟩, ⟨789, true, (6219/31250)⟩, ⟨479, true, (107017/500000)⟩, ⟨689, true, (127459/500000)⟩, ⟨29, true, (228647/1000000)⟩, ⟨168, true, (124901/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨38, true, (79237/200000)⟩, ⟨28, true, (95053/200000)⟩, ⟨24, true, (514419/1000000)⟩, ⟨789, true, (6219/31250)⟩, ⟨479, true, (107017/500000)⟩, ⟨689, true, (127459/500000)⟩, ⟨29, true, (228647/1000000)⟩, ⟨168, true, (124901/1000000)⟩, ⟨178, true, (124991/1000000)⟩, ⟨346, true, (3211/25000)⟩, ⟨267, true, (95299/500000)⟩, ⟨237, true, (122319/500000)⟩, ⟨136, true, (32333/200000)⟩, ⟨469, true, (79297/250000)⟩, ⟨79, true, (130249/1000000)⟩, ⟨137, true, (191519/1000000)⟩, ⟨268, true, (17527/125000)⟩, ⟨126, true, (17597/62500)⟩, ⟨26, true, (242049/1000000)⟩, ⟨14, true, (165403/1000000)⟩, ⟨148, true, (164127/1000000)⟩, ⟨489, true, (119659/1000000)⟩, ⟨47, true, (164343/1000000)⟩, ⟨18, true, (4979/31250)⟩, ⟨169, true, (14161/40000)⟩, ⟨145, true, (363583/1000000)⟩, ⟨378, true, (176849/500000)⟩, ⟨245, true, (405803/1000000)⟩, ⟨25, true, (204867/500000)⟩, ⟨478, true, (109883/1000000)⟩, ⟨78, true, (214103/1000000)⟩, ⟨457, true, (177583/1000000)⟩, ⟨368, true, (1071/8000)⟩, ⟨179, true, (34657/250000)⟩, ⟨467, true, (174367/1000000)⟩, ⟨146, true, (112183/500000)⟩, ⟨269, true, (7419/20000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 17, 18, 19, 20, 22, 23, 27, 28, 29, 30, 32, 33, 34, 36, 38, 46, 48, 50, 51, 54, 56, 57, 59, 60, 64, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.polynomial 69, [22, 59, 31], ⟨45, true, (217463/500000)⟩⟩, ⟨.polynomial 37, [23, 15, 5], ⟨49, true, (254313/500000)⟩⟩, ⟨.polynomial 86, [32, 16, 5], ⟨89, true, (1698/3125)⟩⟩, ⟨.polynomial 38, [14, 56, 52], ⟨239, true, (215319/500000)⟩⟩, ⟨.polynomial 71, [59, 21, 39], ⟨124, true, (299459/500000)⟩⟩, ⟨.polynomial 40, [60, 15, 39], ⟨247, true, (91593/200000)⟩⟩, ⟨.polynomial 107, [61, 42, 19], ⟨249, true, (390569/500000)⟩⟩, ⟨.polynomial 108, [24, 23, 14], ⟨128, true, (546669/1000000)⟩⟩]
def state116 : List Endpoint := [⟨128, true, (546669/1000000)⟩, ⟨249, true, (390569/500000)⟩, ⟨247, true, (91593/200000)⟩, ⟨124, true, (299459/500000)⟩, ⟨239, true, (215319/500000)⟩, ⟨89, true, (1698/3125)⟩, ⟨49, true, (254313/500000)⟩, ⟨45, true, (217463/500000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 43, [18, 61, 49], ⟨269, true, (188299/500000)⟩⟩, ⟨.polynomial 113, [25, 0, 14], ⟨289, true, (192933/250000)⟩⟩, ⟨.polynomial 95, [19, 22, 45], ⟨134, true, (514471/1000000)⟩⟩, ⟨.polynomial 128, [20, 62, 45], ⟨347, true, (395807/1000000)⟩⟩, ⟨.polynomial 121, [27, 61, 45], ⟨139, true, (423147/1000000)⟩⟩, ⟨.polynomial 129, [45, 63, 18], ⟨389, true, (481793/1000000)⟩⟩, ⟨.polynomial 97, [60, 18, 47], ⟨149, true, (222831/500000)⟩⟩, ⟨.polynomial 130, [23, 48, 18], ⟨189, true, (462627/1000000)⟩⟩]
def state117 : List Endpoint := [⟨189, true, (462627/1000000)⟩, ⟨149, true, (222831/500000)⟩, ⟨389, true, (481793/1000000)⟩, ⟨139, true, (423147/1000000)⟩, ⟨347, true, (395807/1000000)⟩, ⟨134, true, (514471/1000000)⟩, ⟨289, true, (192933/250000)⟩, ⟨269, true, (188299/500000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 98, [41], ⟨134, false, (636417/1000000)⟩⟩, ⟨.polynomial 98, [6], ⟨145, false, (485529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 34, 75, 36, 17, 45, 66], ⟨456, true, (226837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 35, 76, 37, 38, 14, 39], ⟨146, true, (234689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 36, 77, 38, 42, 14, 49], ⟨467, true, (179391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [61, 37, 78, 39, 19, 14, 42], ⟨469, true, (321293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [62, 38, 79, 40, 45, 14], ⟨168, true, (127141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [63, 39, 80, 41, 20, 13], ⟨689, true, (257059/1000000)⟩⟩]
def state118 : List Endpoint := [⟨689, true, (257059/1000000)⟩, ⟨168, true, (127141/1000000)⟩, ⟨469, true, (321293/1000000)⟩, ⟨467, true, (179391/1000000)⟩, ⟨146, true, (234689/1000000)⟩, ⟨456, true, (226837/1000000)⟩, ⟨145, false, (485529/1000000)⟩, ⟨134, false, (636417/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 55, 83, 46, 82, 9, 67], ⟨179, true, (35133/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [63, 3, 16, 80, 27, 31], ⟨26, true, (245287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 4, 17, 81, 86, 45, 84], ⟨16, true, (31027/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [65, 5, 18, 82, 65], ⟨269, false, (231101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 32, 81, 22, 88, 47, 86], ⟨17, true, (50341/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [1, 70, 82, 39, 56, 10, 76], ⟨457, true, (45717/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [2, 71, 83, 40, 20, 6], ⟨789, true, (207003/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,3, false⟩, [68, 7, 22, 47, 87, 27], ⟨236, true, (108849/1000000)⟩⟩]
def state119 : List Endpoint := [⟨236, true, (108849/1000000)⟩, ⟨789, true, (207003/1000000)⟩, ⟨457, true, (45717/250000)⟩, ⟨17, true, (50341/500000)⟩, ⟨269, false, (231101/500000)⟩, ⟨16, true, (31027/250000)⟩, ⟨26, true, (245287/1000000)⟩, ⟨179, true, (35133/250000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨236, true, (108849/1000000)⟩, ⟨789, true, (207003/1000000)⟩, ⟨457, true, (45717/250000)⟩, ⟨17, true, (50341/500000)⟩, ⟨16, true, (31027/250000)⟩, ⟨26, true, (245287/1000000)⟩, ⟨179, true, (35133/250000)⟩, ⟨689, true, (257059/1000000)⟩, ⟨168, true, (127141/1000000)⟩, ⟨467, true, (179391/1000000)⟩, ⟨146, true, (234689/1000000)⟩, ⟨145, false, (485529/1000000)⟩, ⟨134, false, (636417/1000000)⟩, ⟨189, true, (462627/1000000)⟩, ⟨149, true, (222831/500000)⟩, ⟨389, true, (481793/1000000)⟩, ⟨139, true, (423147/1000000)⟩, ⟨347, true, (395807/1000000)⟩, ⟨289, true, (192933/250000)⟩, ⟨128, true, (546669/1000000)⟩, ⟨249, true, (390569/500000)⟩, ⟨247, true, (91593/200000)⟩, ⟨239, true, (215319/500000)⟩, ⟨89, true, (1698/3125)⟩, ⟨49, true, (254313/500000)⟩, ⟨45, true, (217463/500000)⟩, ⟨38, true, (79237/200000)⟩, ⟨28, true, (95053/200000)⟩, ⟨24, true, (514419/1000000)⟩, ⟨346, true, (3211/25000)⟩, ⟨136, true, (32333/200000)⟩, ⟨14, true, (165403/1000000)⟩, ⟨148, true, (164127/1000000)⟩, ⟨169, true, (14161/40000)⟩, ⟨378, true, (176849/500000)⟩, ⟨25, true, (204867/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 41, 44, 51, 52, 56, 58, 60, 73, 74, 76, 77, 78, 80, 83, 84, 86, 87, 89, 90, 92] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [12, 10, 30, 29, 12], ⟨136, false, (34161/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [12, 39, 41, 3, 29, 36, 49], ⟨27, true, (58597/250000)⟩⟩]
def state120 : List Endpoint := [⟨27, true, (58597/250000)⟩, ⟨136, false, (34161/125000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-95053/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-79237/200000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-1698/3125),[])]
def factor4 : Polynomial := [((282537/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-254313/500000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-165403/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-215319/500000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-192933/250000),[])]
def factor10 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-546669/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-390569/500000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-279/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-481793/1000000),[])]
def factor15 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((636417/1000000),[])]
def factor16 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-423147/1000000),[])]
def factor17 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor18 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-164127/1000000),[])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-462627/1000000),[])]
def factor20 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-222831/500000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-245287/1000000),[])]
def factor22 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-108849/1000000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-14161/40000),[])]
def factor25 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-31027/250000),[])]
def factor26 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((34161/125000),[])]
def factor27 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-58597/250000),[])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-176849/500000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-35133/250000),[])]
def factor31 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-50341/500000),[])]
def factor32 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-395807/1000000),[])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-179391/1000000),[])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-257059/1000000),[])]
def factor37 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-207003/1000000),[])]
def factor38 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-234689/1000000),[])]
def factor39 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-127141/1000000),[])]
def factor43 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-91593/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state120, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (95053/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((95053/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (79237/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((79237/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (1698/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((1698/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (217463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((217463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (254313/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((254313/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (165403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((165403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (215319/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((215319/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (192933/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((192933/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (546669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((546669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (390569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((390569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (481793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((481793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (636417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((636417/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (423147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((423147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (164127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((164127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (462627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((462627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (222831/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((222831/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (245287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((245287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (108849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((108849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (14161/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((14161/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (31027/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((31027/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, false, (34161/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,6)) ≤ (((34161/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (58597/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((58597/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (176849/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((176849/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (35133/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((35133/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (50341/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((50341/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (395807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((395807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (179391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((179391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (257059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((257059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (207003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((207003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (234689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((234689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (127141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((127141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (91593/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((91593/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((169609/500000),(108671/250000)), ((34619/200000),(75773/250000)), ((603733/1000000),(870561/1000000)), ((23343/55000),(35197/62500)), ((90419/200000),(42411/50000)), ((267047/500000),(75637/125000)), ((309161/500000),(144273/200000)), ((162711/500000),(15527/40000)), ((378677/1000000),(462999/1000000)), ((583803/1000000),(643233/1000000)), ((944827/1000000),1), ((358407/1000000),(493203/1000000)), ((34619/200000),(28093/100000)), ((59309/62500),1)]

def box0 : Box := [((169609/500000),(31657/55000)), ((34619/200000),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(871373/1000000)), ((23343/55000),(220/251)), ((500793/1000000),(220/251)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((51607/62500),1), ((152893/1000000),(31657/55000)), ((31/251),(31657/55000)), ((429183/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(169609/500000)⟩, ⟨0,10,true,(51607/62500)⟩, ⟨1,1,true,(34619/200000)⟩, ⟨1,5,true,(500793/1000000)⟩, ⟨2,11,true,(152893/1000000)⟩, ⟨3,13,true,(193833/250000)⟩, ⟨4,3,false,(871373/1000000)⟩, ⟨5,13,true,(429183/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((169609/500000),(31657/55000)), ((34619/200000),(75773/250000)), ((603733/1000000),(220/251)), ((23343/55000),(871373/1000000)), ((23343/55000),(220/251)), ((504621/1000000),(220/251)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((944827/1000000),1), ((152893/1000000),(31657/55000)), ((34619/200000),(133489/250000)), ((933277/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(504621/1000000)⟩, ⟨7,12,true,(34619/200000)⟩, ⟨8,1,false,(445857/1000000)⟩, ⟨8,2,true,(603733/1000000)⟩, ⟨9,1,false,(75773/250000)⟩, ⟨9,10,true,(944827/1000000)⟩, ⟨9,12,false,(133489/250000)⟩, ⟨9,13,true,(933277/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((169609/500000),(31657/55000)), ((34619/200000),(75773/250000)), ((603733/1000000),(870561/1000000)), ((23343/55000),(351789/500000)), ((90419/200000),(220/251)), ((267047/500000),(189701/250000)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((944827/1000000),1), ((198603/1000000),(31657/55000)), ((34619/200000),(28093/100000)), ((236163/250000),1)]
def cutGroup2 : List Cut := [⟨10,5,true,(267047/500000)⟩, ⟨11,12,false,(28093/100000)⟩, ⟨11,13,true,(236163/250000)⟩, ⟨12,4,true,(90419/200000)⟩, ⟨13,2,false,(870561/1000000)⟩, ⟨14,11,true,(198603/1000000)⟩, ⟨15,3,false,(351789/500000)⟩, ⟨16,5,false,(189701/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((169609/500000),(31657/55000)), ((34619/200000),(75773/250000)), ((603733/1000000),(870561/1000000)), ((23343/55000),(81381/125000)), ((90419/200000),(42411/50000)), ((267047/500000),(75637/125000)), ((6419/15625),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((944827/1000000),1), ((198603/1000000),(271249/500000)), ((34619/200000),(28093/100000)), ((59309/62500),1)]
def cutGroup3 : List Cut := [⟨17,4,false,(42411/50000)⟩, ⟨17,11,false,(56369/100000)⟩, ⟨18,11,false,(271249/500000)⟩, ⟨19,5,false,(334863/500000)⟩, ⟨20,3,false,(81381/125000)⟩, ⟨20,5,false,(75637/125000)⟩, ⟨20,13,true,(59309/62500)⟩, ⟨21,6,true,(6419/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((169609/500000),(224439/500000)), ((34619/200000),(75773/250000)), ((603733/1000000),(870561/1000000)), ((23343/55000),(81381/125000)), ((90419/200000),(42411/50000)), ((267047/500000),(75637/125000)), ((6649/12500),(794451/1000000)), ((156063/1000000),(5493/10000)), ((52727/250000),(590813/1000000)), ((258709/500000),(220/251)), ((944827/1000000),1), ((198603/1000000),(493203/1000000)), ((34619/200000),(28093/100000)), ((59309/62500),1)]
def cutGroup4 : List Cut := [⟨22,7,true,(156063/1000000)⟩, ⟨23,6,false,(794451/1000000)⟩, ⟨23,11,false,(493203/1000000)⟩, ⟨24,6,true,(6649/12500)⟩, ⟨25,0,false,(224439/500000)⟩, ⟨26,7,false,(5493/10000)⟩, ⟨27,8,true,(52727/250000)⟩, ⟨28,8,false,(590813/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((169609/500000),(108671/250000)), ((34619/200000),(75773/250000)), ((603733/1000000),(870561/1000000)), ((23343/55000),(81381/125000)), ((90419/200000),(42411/50000)), ((267047/500000),(75637/125000)), ((275639/500000),(794451/1000000)), ((156063/1000000),(257427/500000)), ((378677/1000000),(130149/250000)), ((583803/1000000),(107781/125000)), ((944827/1000000),1), ((198603/1000000),(493203/1000000)), ((34619/200000),(28093/100000)), ((59309/62500),1)]
def cutGroup5 : List Cut := [⟨29,9,false,(107781/125000)⟩, ⟨30,8,true,(36447/125000)⟩, ⟨31,0,false,(108671/250000)⟩, ⟨31,8,true,(378677/1000000)⟩, ⟨32,8,false,(130149/250000)⟩, ⟨32,9,true,(583803/1000000)⟩, ⟨33,6,true,(275639/500000)⟩, ⟨34,7,false,(257427/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((169609/500000),(108671/250000)), ((34619/200000),(75773/250000)), ((603733/1000000),(870561/1000000)), ((23343/55000),(288357/500000)), ((90419/200000),(42411/50000)), ((267047/500000),(75637/125000)), ((309161/500000),(794451/1000000)), ((156063/1000000),(15527/40000)), ((378677/1000000),(462999/1000000)), ((583803/1000000),(643233/1000000)), ((944827/1000000),1), ((198603/1000000),(493203/1000000)), ((34619/200000),(28093/100000)), ((59309/62500),1)]
def cutGroup6 : List Cut := [⟨35,6,true,(309161/500000)⟩, ⟨35,9,false,(90819/125000)⟩, ⟨36,7,false,(416259/1000000)⟩, ⟨37,8,false,(462999/1000000)⟩, ⟨37,9,false,(643233/1000000)⟩, ⟨38,7,false,(203457/500000)⟩, ⟨39,3,false,(288357/500000)⟩, ⟨40,7,false,(15527/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨41,3,false,(35197/62500)⟩, ⟨41,6,false,(144273/200000)⟩, ⟨41,7,true,(162711/500000)⟩, ⟨42,11,true,(358407/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state120, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state120, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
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
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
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
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  exact coordinate_false p hbox hs hstate120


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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmppmp
